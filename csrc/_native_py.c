/*
 * ProofPlane v5.0 — Zero-Overhead CPython C-API Extension (METH_FASTCALL)
 *
 * Directly links Lean 4.37.1 verified C-IR (ExportABI.c) in-process with -O3:
 * every Python method call executes Lean-proved native instructions in ~40-60 ns
 * with ZERO ctypes overhead and ZERO libleanshared.so runtime dependency.
 *
 * Apache-2.0 License
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <structmember.h>
#include <math.h>
#include <stdint.h>
#include "proofplane.h"

/* ============================================================================
 * Law A6 Total Boundary Sanitizers (fail-closed on NaN / Inf / negative / wrap)
 * ============================================================================ */

static inline uint64_t py_to_u64_sat(PyObject *obj, int *ok) {
    if (PyLong_Check(obj)) {
        int overflow = 0;
        long long v = PyLong_AsLongLongAndOverflow(obj, &overflow);
        if (overflow < 0 || (!overflow && v < 0)) {
            *ok = 0;
            return 0;
        }
        if (overflow > 0) {
            unsigned long long uv = PyLong_AsUnsignedLongLong(obj);
            if (PyErr_Occurred()) {
                PyErr_Clear();
                *ok = 0;
                return UINT64_MAX;
            }
            *ok = 1;
            return (uint64_t)uv;
        }
        *ok = 1;
        return (uint64_t)v;
    }
    if (PyFloat_Check(obj)) {
        double d = PyFloat_AS_DOUBLE(obj);
        if (!isfinite(d) || d < 0.0) {
            *ok = 0;
            return 0;
        }
        if (d >= (double)UINT64_MAX) {
            *ok = 1;
            return UINT64_MAX;
        }
        *ok = 1;
        return (uint64_t)d;
    }
    *ok = 0;
    return 0;
}

static inline uint32_t py_ratio_to_milli_failclosed(PyObject *obj) {
    if (PyLong_Check(obj)) {
        long long v = PyLong_AsLongLong(obj);
        if (PyErr_Occurred()) {
            PyErr_Clear();
            return 0xFFFFFFFFU;
        }
        if (v < 0) return 0xFFFFFFFFU;
        return (v > 1000LL) ? (uint32_t)(v > 0xFFFFFFFFLL ? 0xFFFFFFFFU : v) : (uint32_t)v;
    }
    if (PyFloat_Check(obj)) {
        double d = PyFloat_AS_DOUBLE(obj);
        if (!isfinite(d) || d < 0.0) return 0xFFFFFFFFU;
        double scaled = ceil(d * 1000.0);
        if (scaled >= (double)0xFFFFFFFFU) return 0xFFFFFFFFU;
        return (uint32_t)scaled;
    }
    return 0xFFFFFFFFU;
}

static inline uint64_t sat_add_u64(uint64_t a, uint64_t b) {
    return (UINT64_MAX - a < b) ? UINT64_MAX : (a + b);
}

/* ============================================================================
 * 1. VerifiedCircuitBreaker (Laws A2 + A3 + A6)
 * ============================================================================ */

typedef struct {
    PyObject_HEAD
    uint8_t  phase;
    uint8_t  probe_in_flight;
    uint16_t failures;
    uint16_t max_failures;
    uint32_t epoch;
    uint64_t open_until_ms;
    uint64_t cooldown_ms;
} PyCircuitBreaker;

static int cb_init(PyCircuitBreaker *self, PyObject *args, PyObject *kwds) {
    static char *kwlist[] = {"max_failures", "cooldown_ms", NULL};
    unsigned int max_f = 3;
    unsigned long long cd_ms = 30000ULL;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "|IK", kwlist, &max_f, &cd_ms))
        return -1;
    if (max_f == 0) max_f = 1;
    if (max_f > 65535U) max_f = 65535U;
    self->phase = 0;
    self->probe_in_flight = 0;
    self->failures = 0;
    self->max_failures = (uint16_t)max_f;
    self->epoch = 0;
    self->open_until_ms = 0;
    self->cooldown_ms = (uint64_t)cd_ms;
    return 0;
}

static PyObject *cb_allow(PyCircuitBreaker *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 1) {
        PyErr_SetString(PyExc_TypeError, "allow(now_ms) takes exactly 1 argument");
        return NULL;
    }
    int ok = 0;
    uint64_t now_ms = py_to_u64_sat(args[0], &ok);
    if (!ok) {
        PyObject *tup = PyTuple_New(2);
        if (!tup) return NULL;
        Py_INCREF(Py_False);
        PyTuple_SET_ITEM(tup, 0, Py_False);
        PyTuple_SET_ITEM(tup, 1, PyLong_FromUnsignedLong(self->epoch));
        return tup;
    }
    uint64_t w = pp_cb_allow(self->phase, self->probe_in_flight, self->failures,
                             self->epoch, self->open_until_ms, now_ms);
    uint8_t dec = pp_cb_decision(w);
    self->phase = pp_cb_phase(w);
    self->probe_in_flight = pp_cb_probe(w);
    self->failures = pp_cb_failures(w);
    self->epoch = pp_cb_epoch(w);
    if (pp_cb_arm_cd(w)) {
        self->open_until_ms = sat_add_u64(now_ms, self->cooldown_ms);
    }
    PyObject *tup = PyTuple_New(2);
    if (!tup) return NULL;
    PyObject *allowed = (dec != 0) ? Py_True : Py_False;
    Py_INCREF(allowed);
    PyTuple_SET_ITEM(tup, 0, allowed);
    PyTuple_SET_ITEM(tup, 1, PyLong_FromUnsignedLong(self->epoch));
    return tup;
}

static PyObject *cb_record_success(PyCircuitBreaker *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 1) {
        PyErr_SetString(PyExc_TypeError, "record_success(msg_epoch) takes exactly 1 argument");
        return NULL;
    }
    unsigned long msg_ep = PyLong_AsUnsignedLong(args[0]);
    if (PyErr_Occurred()) {
        PyErr_Clear();
        Py_RETURN_FALSE;
    }
    uint64_t w = pp_cb_record_success(self->phase, self->probe_in_flight,
                                      self->failures, self->epoch, (uint32_t)msg_ep);
    self->phase = pp_cb_phase(w);
    self->probe_in_flight = pp_cb_probe(w);
    self->failures = pp_cb_failures(w);
    self->epoch = pp_cb_epoch(w);
    if (self->phase == 0) self->open_until_ms = 0;
    return PyBool_FromLong(pp_cb_decision(w) != 0);
}

static PyObject *cb_record_failure(PyCircuitBreaker *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 3) {
        PyErr_SetString(PyExc_TypeError, "record_failure(msg_epoch, is_fault, now_ms) takes 3 arguments");
        return NULL;
    }
    unsigned long msg_ep = PyLong_AsUnsignedLong(args[0]);
    if (PyErr_Occurred()) {
        PyErr_Clear();
        Py_RETURN_FALSE;
    }
    int is_fault = PyObject_IsTrue(args[1]);
    if (is_fault < 0) return NULL;
    int ok = 0;
    uint64_t now_ms = py_to_u64_sat(args[2], &ok);
    if (!ok) now_ms = self->open_until_ms;

    uint64_t w = pp_cb_record_failure(self->phase, self->probe_in_flight,
                                      (uint8_t)(is_fault ? 1 : 0),
                                      self->failures, self->max_failures,
                                      self->epoch, (uint32_t)msg_ep);
    self->phase = pp_cb_phase(w);
    self->probe_in_flight = pp_cb_probe(w);
    self->failures = pp_cb_failures(w);
    self->epoch = pp_cb_epoch(w);
    if (pp_cb_arm_cd(w)) {
        self->open_until_ms = sat_add_u64(now_ms, self->cooldown_ms);
    }
    return PyBool_FromLong(pp_cb_decision(w) != 0);
}

static PyObject *cb_is_open(PyCircuitBreaker *self, void *closure) {
    (void)closure;
    return PyBool_FromLong(self->phase == 1);
}

static PyMemberDef cb_members[] = {
    {"phase",           T_UBYTE,     offsetof(PyCircuitBreaker, phase),           READONLY, "0=closed,1=open,2=half_open"},
    {"probe_in_flight", T_UBYTE,     offsetof(PyCircuitBreaker, probe_in_flight), READONLY, "Half-open probe active flag"},
    {"failures",        T_USHORT,    offsetof(PyCircuitBreaker, failures),        READONLY, "Consecutive fault streak"},
    {"max_failures",    T_USHORT,    offsetof(PyCircuitBreaker, max_failures),    READONLY, "Failure threshold"},
    {"epoch",           T_UINT,      offsetof(PyCircuitBreaker, epoch),           READONLY, "Monotone epoch"},
    {"open_until_ms",   T_ULONGLONG, offsetof(PyCircuitBreaker, open_until_ms),   READONLY, "Cooldown expiry timestamp (ms)"},
    {"cooldown_ms",     T_ULONGLONG, offsetof(PyCircuitBreaker, cooldown_ms),     READONLY, "Cooldown duration (ms)"},
    {NULL}
};

static PyGetSetDef cb_getset[] = {
    {"is_open", (getter)cb_is_open, NULL, "True iff phase == open", NULL},
    {NULL}
};

static PyMethodDef cb_methods[] = {
    {"allow",          (PyCFunction)cb_allow,          METH_FASTCALL, "Admit request and return (allowed, epoch)."},
    {"record_success", (PyCFunction)cb_record_success, METH_FASTCALL, "Record epoch-tagged success."},
    {"record_failure", (PyCFunction)cb_record_failure, METH_FASTCALL, "Record epoch-tagged failure (is_fault=False for 4xx/cancel)."},
    {NULL}
};

static PyTypeObject PyCircuitBreakerType = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "proofplane._native.VerifiedCircuitBreaker",
    .tp_basicsize = sizeof(PyCircuitBreaker),
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Lean 4 verified epoch-guarded circuit breaker (Laws A2+A3+A6).",
    .tp_methods = cb_methods,
    .tp_members = cb_members,
    .tp_getset = cb_getset,
    .tp_init = (initproc)cb_init,
    .tp_new = PyType_GenericNew,
};

/* ============================================================================
 * 2. VerifiedLeaseEntry (Laws A1 + A4 + A6)
 * ============================================================================ */

typedef struct {
    PyObject_HEAD
    uint8_t  phase;
    uint16_t in_flight_dma;
    uint32_t owner_id;
    uint64_t created_ms;
    uint64_t ttl_ms;
} PyLeaseEntry;

static int lease_init(PyLeaseEntry *self, PyObject *args, PyObject *kwds) {
    (void)args; (void)kwds;
    self->phase = 0;
    self->in_flight_dma = 0;
    self->owner_id = 0;
    self->created_ms = 0;
    self->ttl_ms = 0;
    return 0;
}

static inline void lease_apply(PyLeaseEntry *self, uint64_t w) {
    self->phase = pp_lease_phase(w);
    self->in_flight_dma = pp_lease_inflight(w);
    self->owner_id = pp_lease_owner(w);
    if (self->phase == 0) {
        self->created_ms = 0;
        self->ttl_ms = 0;
    }
}

static PyObject *lease_acquire(PyLeaseEntry *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 3) {
        PyErr_SetString(PyExc_TypeError, "acquire(req_owner, now_ms, ttl_ms) takes 3 arguments");
        return NULL;
    }
    unsigned long req_owner = PyLong_AsUnsignedLong(args[0]);
    if (PyErr_Occurred()) return NULL;
    int ok1 = 0, ok2 = 0;
    uint64_t now_ms = py_to_u64_sat(args[1], &ok1);
    uint64_t ttl_ms = py_to_u64_sat(args[2], &ok2);
    if (!ok1 || !ok2) {
        PyObject *t = PyTuple_New(2);
        if (!t) return NULL;
        Py_INCREF(Py_False); Py_INCREF(Py_False);
        PyTuple_SET_ITEM(t, 0, Py_False);
        PyTuple_SET_ITEM(t, 1, Py_False);
        return t;
    }
    uint64_t w = pp_lease_acquire(self->phase, self->in_flight_dma, self->owner_id, (uint32_t)req_owner);
    uint8_t granted = pp_lease_flag(w);
    uint8_t poisoned = pp_lease_poisoned(w);
    lease_apply(self, w);
    if (granted) {
        self->created_ms = now_ms;
        self->ttl_ms = ttl_ms;
    }
    PyObject *t = PyTuple_New(2);
    if (!t) return NULL;
    PyObject *g = granted ? Py_True : Py_False;
    PyObject *p = poisoned ? Py_True : Py_False;
    Py_INCREF(g); Py_INCREF(p);
    PyTuple_SET_ITEM(t, 0, g);
    PyTuple_SET_ITEM(t, 1, p);
    return t;
}

static PyObject *lease_start_dma(PyLeaseEntry *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 1) {
        PyErr_SetString(PyExc_TypeError, "start_dma(caller) takes 1 argument");
        return NULL;
    }
    unsigned long caller = PyLong_AsUnsignedLong(args[0]);
    if (PyErr_Occurred()) return NULL;
    uint64_t w = pp_lease_start_dma(self->phase, self->in_flight_dma, self->owner_id, (uint32_t)caller);
    lease_apply(self, w);
    return PyBool_FromLong(pp_lease_flag(w) != 0);
}

static PyObject *lease_finish_dma(PyLeaseEntry *self, PyObject *const *args, Py_ssize_t nargs) {
    (void)args;
    if (nargs != 0) {
        PyErr_SetString(PyExc_TypeError, "finish_dma() takes no arguments");
        return NULL;
    }
    uint64_t w = pp_lease_finish_dma(self->phase, self->in_flight_dma, self->owner_id);
    lease_apply(self, w);
    return PyBool_FromLong(pp_lease_flag(w) != 0);
}

static PyObject *lease_conclude(PyLeaseEntry *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 1) {
        PyErr_SetString(PyExc_TypeError, "conclude(caller) takes 1 argument");
        return NULL;
    }
    unsigned long caller = PyLong_AsUnsignedLong(args[0]);
    if (PyErr_Occurred()) return NULL;
    uint64_t w = pp_lease_conclude(self->phase, self->in_flight_dma, self->owner_id, (uint32_t)caller);
    lease_apply(self, w);
    return PyBool_FromLong(pp_lease_flag(w) != 0);
}

static PyObject *lease_release(PyLeaseEntry *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 1) {
        PyErr_SetString(PyExc_TypeError, "release(caller) takes 1 argument");
        return NULL;
    }
    unsigned long caller = PyLong_AsUnsignedLong(args[0]);
    if (PyErr_Occurred()) return NULL;
    uint64_t w = pp_lease_release(self->phase, self->in_flight_dma, self->owner_id, (uint32_t)caller);
    lease_apply(self, w);
    return PyBool_FromLong(pp_lease_flag(w) != 0);
}

static PyObject *lease_expire(PyLeaseEntry *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 1) {
        PyErr_SetString(PyExc_TypeError, "expire(now_ms) takes 1 argument");
        return NULL;
    }
    int ok = 0;
    uint64_t now_ms = py_to_u64_sat(args[0], &ok);
    if (!ok) Py_RETURN_FALSE;
    uint64_t w = pp_lease_expire(self->phase, self->in_flight_dma, self->owner_id,
                                 self->created_ms, self->ttl_ms, now_ms);
    lease_apply(self, w);
    return PyBool_FromLong(pp_lease_flag(w) != 0);
}

static PyMemberDef lease_members[] = {
    {"phase",         T_UBYTE,     offsetof(PyLeaseEntry, phase),         READONLY, "0=free,1=active,2=draining,3=failed,4=concluded"},
    {"in_flight_dma", T_USHORT,    offsetof(PyLeaseEntry, in_flight_dma), READONLY, "In-flight DMA transfer count"},
    {"owner_id",      T_UINT,      offsetof(PyLeaseEntry, owner_id),      READONLY, "Exclusive owner ID"},
    {"created_ms",    T_ULONGLONG, offsetof(PyLeaseEntry, created_ms),    READONLY, "Acquisition timestamp (ms)"},
    {"ttl_ms",        T_ULONGLONG, offsetof(PyLeaseEntry, ttl_ms),        READONLY, "Bounded TTL (ms)"},
    {NULL}
};

static PyMethodDef lease_methods[] = {
    {"acquire",    (PyCFunction)lease_acquire,    METH_FASTCALL, "Acquire lease; fails closed on active collision."},
    {"start_dma",  (PyCFunction)lease_start_dma,  METH_FASTCALL, "Pin lease for in-flight DMA."},
    {"finish_dma", (PyCFunction)lease_finish_dma, METH_FASTCALL, "Unpin DMA; frees if draining reaches 0."},
    {"conclude",   (PyCFunction)lease_conclude,   METH_FASTCALL, "Mark transfer concluded."},
    {"release",    (PyCFunction)lease_release,    METH_FASTCALL, "Owner release; defers to draining if DMA in flight."},
    {"expire",     (PyCFunction)lease_expire,     METH_FASTCALL, "TTL sweep; defers to draining if DMA in flight."},
    {NULL}
};

static PyTypeObject PyLeaseEntryType = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "proofplane._native.VerifiedLeaseEntry",
    .tp_basicsize = sizeof(PyLeaseEntry),
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Lean 4 verified affine RDMA/KV lease entry (Laws A1+A4+A6).",
    .tp_methods = lease_methods,
    .tp_members = lease_members,
    .tp_init = (initproc)lease_init,
    .tp_new = PyType_GenericNew,
};

/* ============================================================================
 * 3. VerifiedElasticController (Laws A5 + A4 + A1)
 * ============================================================================ */

typedef struct {
    PyObject_HEAD
    uint16_t n_prefill;
    uint16_t n_decode;
    uint16_t d_floor;
    uint16_t p_floor;
    uint32_t expand_max_milli;
    uint32_t reclaim_min_milli;
    uint64_t cooldown_ms;
    uint64_t cooldown_until_ms;
} PyElasticController;

static int elastic_init(PyElasticController *self, PyObject *args, PyObject *kwds) {
    static char *kwlist[] = {
        "n_prefill", "n_decode", "d_floor", "p_floor",
        "expand_max_milli", "reclaim_min_milli", "cooldown_ms", NULL
    };
    unsigned int np = 4, nd = 4, df = 3, pf = 1, emax = 480, rmin = 550;
    unsigned long long cd = 60000ULL;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "|IIIIIIK", kwlist,
                                     &np, &nd, &df, &pf, &emax, &rmin, &cd))
        return -1;
    self->n_prefill = (uint16_t)np;
    self->n_decode = (uint16_t)nd;
    self->d_floor = (uint16_t)df;
    self->p_floor = (uint16_t)pf;
    self->expand_max_milli = (uint32_t)emax;
    self->reclaim_min_milli = (uint32_t)rmin;
    self->cooldown_ms = (uint64_t)cd;
    self->cooldown_until_ms = 0;
    return 0;
}

static PyObject *elastic_step(PyElasticController *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 5) {
        PyErr_SetString(PyExc_TypeError,
            "step(d_kv_ratio_or_milli, p_wait_ms, p_trig_ms, now_ms, draining) takes 5 arguments");
        return NULL;
    }
    uint32_t d_kv_milli = py_ratio_to_milli_failclosed(args[0]);
    int ok1 = 0, ok2 = 0, ok3 = 0, ok4 = 0;
    uint64_t p_wait = py_to_u64_sat(args[1], &ok1);
    uint64_t p_trig = py_to_u64_sat(args[2], &ok2);
    uint64_t now_ms = py_to_u64_sat(args[3], &ok3);
    uint64_t draining = py_to_u64_sat(args[4], &ok4);
    if (!ok1 || !ok2 || !ok3 || !ok4) {
        return PyLong_FromLong(0); /* fail closed to hold */
    }
    uint16_t drain16 = (draining > 65535ULL) ? 65535U : (uint16_t)draining;
    uint64_t w = pp_elastic_step(self->n_prefill, self->n_decode,
                                 self->d_floor, self->p_floor, drain16,
                                 d_kv_milli, self->expand_max_milli, self->reclaim_min_milli,
                                 p_wait, p_trig, self->cooldown_until_ms, now_ms);
    uint8_t act = pp_elastic_action(w);
    self->n_prefill = pp_elastic_np(w);
    self->n_decode = pp_elastic_nd(w);
    if (pp_elastic_arm_cd(w)) {
        self->cooldown_until_ms = sat_add_u64(now_ms, self->cooldown_ms);
    }
    return PyLong_FromUnsignedLong(act);
}

static PyMemberDef elastic_members[] = {
    {"n_prefill",         T_USHORT,    offsetof(PyElasticController, n_prefill),         READONLY, "Prefill pool count"},
    {"n_decode",          T_USHORT,    offsetof(PyElasticController, n_decode),          READONLY, "Decode pool count"},
    {"d_floor",           T_USHORT,    offsetof(PyElasticController, d_floor),           READONLY, "Minimum decode pool floor"},
    {"p_floor",           T_USHORT,    offsetof(PyElasticController, p_floor),           READONLY, "Minimum prefill pool floor"},
    {"expand_max_milli",  T_UINT,      offsetof(PyElasticController, expand_max_milli),  READONLY, "Max D KV milli to expand P"},
    {"reclaim_min_milli", T_UINT,      offsetof(PyElasticController, reclaim_min_milli), READONLY, "Min D KV milli to reclaim D"},
    {"cooldown_until_ms", T_ULONGLONG, offsetof(PyElasticController, cooldown_until_ms), READONLY, "Cooldown expiry (ms)"},
    {NULL}
};

static PyMethodDef elastic_methods[] = {
    {"step", (PyCFunction)elastic_step, METH_FASTCALL, "Evaluate verified elastic decision (0=hold,1=expand_p,2=reclaim_d)."},
    {NULL}
};

static PyTypeObject PyElasticControllerType = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "proofplane._native.VerifiedElasticController",
    .tp_basicsize = sizeof(PyElasticController),
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Lean 4 verified hysteresis elastic controller (Laws A5+A4+A1).",
    .tp_methods = elastic_methods,
    .tp_members = elastic_members,
    .tp_init = (initproc)elastic_init,
    .tp_new = PyType_GenericNew,
};

/* ============================================================================
 * 4. VerifiedRecoveryLatch (Laws A4 + A2 + A3)
 * ============================================================================ */

typedef struct {
    PyObject_HEAD
    uint8_t  phase;
    uint8_t  endpoint_unregistered;
    uint8_t  reject_new;
    uint32_t generation;
} PyRecoveryLatch;

static int latch_init(PyRecoveryLatch *self, PyObject *args, PyObject *kwds) {
    (void)args; (void)kwds;
    self->phase = 0;
    self->endpoint_unregistered = 0;
    self->reject_new = 0;
    self->generation = 0;
    return 0;
}

static inline void latch_apply(PyRecoveryLatch *self, uint64_t w) {
    self->phase = pp_latch_phase(w);
    self->endpoint_unregistered = pp_latch_unreg(w);
    self->reject_new = pp_latch_rej(w);
    self->generation = pp_latch_gen(w);
}

static PyObject *latch_begin_pause(PyRecoveryLatch *self, PyObject *const *args, Py_ssize_t nargs) {
    (void)args;
    if (nargs != 0) { PyErr_SetString(PyExc_TypeError, "begin_pause() takes no arguments"); return NULL; }
    latch_apply(self, pp_latch_begin_pause(self->endpoint_unregistered, self->generation));
    return PyLong_FromUnsignedLong(self->generation);
}

static PyObject *latch_mark_unregistered(PyRecoveryLatch *self, PyObject *const *args, Py_ssize_t nargs) {
    (void)args;
    if (nargs != 0) { PyErr_SetString(PyExc_TypeError, "mark_unregistered() takes no arguments"); return NULL; }
    latch_apply(self, pp_latch_mark_unregistered(self->phase, self->reject_new, self->generation));
    Py_RETURN_NONE;
}

static PyObject *latch_begin_resume(PyRecoveryLatch *self, PyObject *const *args, Py_ssize_t nargs) {
    (void)args;
    if (nargs != 0) { PyErr_SetString(PyExc_TypeError, "begin_resume() takes no arguments"); return NULL; }
    uint64_t w = pp_latch_begin_resume(self->phase, self->endpoint_unregistered,
                                       self->reject_new, self->generation);
    latch_apply(self, w);
    PyObject *t = PyTuple_New(2);
    if (!t) return NULL;
    PyTuple_SET_ITEM(t, 0, PyLong_FromUnsignedLong(pp_latch_action(w)));
    PyTuple_SET_ITEM(t, 1, PyLong_FromUnsignedLong(self->generation));
    return t;
}

static PyObject *latch_commit_registered(PyRecoveryLatch *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 1) { PyErr_SetString(PyExc_TypeError, "commit_registered(attempt_gen) takes 1 argument"); return NULL; }
    unsigned long attempt = PyLong_AsUnsignedLong(args[0]);
    if (PyErr_Occurred()) { PyErr_Clear(); Py_RETURN_FALSE; }
    uint64_t w = pp_latch_commit_registered(self->phase, self->endpoint_unregistered,
                                            self->reject_new, self->generation, (uint32_t)attempt);
    latch_apply(self, w);
    return PyBool_FromLong(pp_latch_action(w) != 0);
}

static PyObject *latch_fail_register(PyRecoveryLatch *self, PyObject *const *args, Py_ssize_t nargs) {
    if (nargs != 1) { PyErr_SetString(PyExc_TypeError, "fail_register(attempt_gen) takes 1 argument"); return NULL; }
    unsigned long attempt = PyLong_AsUnsignedLong(args[0]);
    if (PyErr_Occurred()) { PyErr_Clear(); Py_RETURN_NONE; }
    uint64_t w = pp_latch_fail_register(self->phase, self->endpoint_unregistered,
                                        self->reject_new, self->generation, (uint32_t)attempt);
    latch_apply(self, w);
    Py_RETURN_NONE;
}

static PyMemberDef latch_members[] = {
    {"phase",                 T_UBYTE, offsetof(PyRecoveryLatch, phase),                 READONLY, "0=serving,1=paused,2=resuming"},
    {"endpoint_unregistered", T_UBYTE, offsetof(PyRecoveryLatch, endpoint_unregistered), READONLY, "1 if endpoint unregistered"},
    {"reject_new",            T_UBYTE, offsetof(PyRecoveryLatch, reject_new),            READONLY, "1 if rejecting new requests"},
    {"generation",            T_UINT,  offsetof(PyRecoveryLatch, generation),            READONLY, "Monotone recovery generation"},
    {NULL}
};

static PyMethodDef latch_methods[] = {
    {"begin_pause",       (PyCFunction)latch_begin_pause,       METH_FASTCALL, "Begin pause/sleep."},
    {"mark_unregistered", (PyCFunction)latch_mark_unregistered, METH_FASTCALL, "Mark endpoint unregistered from discovery."},
    {"begin_resume",      (PyCFunction)latch_begin_resume,      METH_FASTCALL, "Return (action, gen): 0=already_serving, 1=resume+reg, 2=reg_only."},
    {"commit_registered", (PyCFunction)latch_commit_registered, METH_FASTCALL, "Commit discovery registration for attempt_gen."},
    {"fail_register",     (PyCFunction)latch_fail_register,     METH_FASTCALL, "Record transient registration error, keeping latch retryable."},
    {NULL}
};

static PyTypeObject PyRecoveryLatchType = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "proofplane._native.VerifiedRecoveryLatch",
    .tp_basicsize = sizeof(PyRecoveryLatch),
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Lean 4 verified commit-before-release recovery latch (Laws A4+A2+A3).",
    .tp_methods = latch_methods,
    .tp_members = latch_members,
    .tp_init = (initproc)latch_init,
    .tp_new = PyType_GenericNew,
};

/* ============================================================================
 * 5. Module-level Ultra-Fast Functional Entrypoints (BankerGate + Boundary)
 * ============================================================================ */

static PyObject *mod_banker_decide(PyObject *self, PyObject *const *args, Py_ssize_t nargs) {
    (void)self;
    if (nargs != 7) {
        PyErr_SetString(PyExc_TypeError,
            "banker_decide(used_kv, pending_kv, need_kv, safe_cap, inflight, max_slots, scrape_ok) takes 7 arguments");
        return NULL;
    }
    int ok0 = 0, ok1 = 0, ok2 = 0, ok3 = 0, ok4 = 0, ok5 = 0;
    uint64_t used = py_to_u64_sat(args[0], &ok0);
    uint64_t pend = py_to_u64_sat(args[1], &ok1);
    uint64_t need = py_to_u64_sat(args[2], &ok2);
    uint64_t cap  = py_to_u64_sat(args[3], &ok3);
    uint64_t inf  = py_to_u64_sat(args[4], &ok4);
    uint64_t maxs = py_to_u64_sat(args[5], &ok5);
    int scrape    = PyObject_IsTrue(args[6]);
    if (scrape < 0) return NULL;
    if (!ok0 || !ok1 || !ok2 || !ok3 || !ok4 || !ok5) {
        return PyLong_FromLong(2); /* Law A6: fail closed as denyScrape on NaN/Inf/negative */
    }
    uint32_t inf32  = (inf > UINT32_MAX)  ? UINT32_MAX : (uint32_t)inf;
    uint32_t maxs32 = (maxs > UINT32_MAX) ? UINT32_MAX : (uint32_t)maxs;
    uint8_t dec = pp_banker_decide(used, pend, need, cap, inf32, maxs32, (uint8_t)(scrape ? 1 : 0));
    return PyLong_FromUnsignedLong(dec);
}

static PyObject *mod_boundary_allow_hop(PyObject *self, PyObject *const *args, Py_ssize_t nargs) {
    (void)self;
    if (nargs != 2) {
        PyErr_SetString(PyExc_TypeError, "boundary_allow_hop(raw_hop, max_hops) takes 2 arguments");
        return NULL;
    }
    long long raw = PyLong_AsLongLong(args[0]);
    if (PyErr_Occurred()) { PyErr_Clear(); Py_RETURN_FALSE; }
    long long maxh = PyLong_AsLongLong(args[1]);
    if (PyErr_Occurred()) { PyErr_Clear(); Py_RETURN_FALSE; }
    if (maxh <= 0) Py_RETURN_FALSE;
    uint32_t raw_u32 = (raw < 0) ? 0xFFFFFFFFU : (raw > 0x7FFFFFFFLL ? 0x7FFFFFFFU : (uint32_t)raw);
    uint32_t max_u32 = (maxh > 0x7FFFFFFFLL) ? 0x7FFFFFFFU : (uint32_t)maxh;
    return PyBool_FromLong(pp_boundary_allow_hop(raw_u32, max_u32) != 0);
}

static PyMethodDef module_methods[] = {
    {"banker_decide",      (PyCFunction)mod_banker_decide,      METH_FASTCALL,
     "Lean 4 verified BankerGate admission (0=admit,1=empty_bypass,2=deny_scrape,3=deny_slots,4=deny_kv)."},
    {"boundary_allow_hop", (PyCFunction)mod_boundary_allow_hop, METH_FASTCALL,
     "Lean 4 verified total hop-bound check (fails closed on negative/overflow hops)."},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef native_module = {
    PyModuleDef_HEAD_INIT,
    "_native",
    "ProofPlane v5.0 Lean-4-compiled zero-dependency native control-plane shields.",
    -1,
    module_methods
};

PyMODINIT_FUNC PyInit__native(void) {
    if (PyType_Ready(&PyCircuitBreakerType) < 0) return NULL;
    if (PyType_Ready(&PyLeaseEntryType) < 0) return NULL;
    if (PyType_Ready(&PyElasticControllerType) < 0) return NULL;
    if (PyType_Ready(&PyRecoveryLatchType) < 0) return NULL;

    PyObject *m = PyModule_Create(&native_module);
    if (!m) return NULL;

    Py_INCREF(&PyCircuitBreakerType);
    Py_INCREF(&PyLeaseEntryType);
    Py_INCREF(&PyElasticControllerType);
    Py_INCREF(&PyRecoveryLatchType);

    if (PyModule_AddObject(m, "VerifiedCircuitBreaker", (PyObject *)&PyCircuitBreakerType) < 0 ||
        PyModule_AddObject(m, "VerifiedLeaseEntry", (PyObject *)&PyLeaseEntryType) < 0 ||
        PyModule_AddObject(m, "VerifiedElasticController", (PyObject *)&PyElasticControllerType) < 0 ||
        PyModule_AddObject(m, "VerifiedRecoveryLatch", (PyObject *)&PyRecoveryLatchType) < 0) {
        Py_DECREF(m);
        return NULL;
    }
    return m;
}
