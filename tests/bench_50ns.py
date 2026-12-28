"""Rigorous Microbenchmark: Lean 4 Compiled C-API Extension vs. ctypes vs. Pure Python.

Measures median & mean latency (ns/op) and throughput (Mops/s) across all 5
verified control-plane automata plus binary size footprint.
"""

from __future__ import annotations

import ctypes
import json
import statistics
import time
from pathlib import Path

from proofplane import (
    VerifiedCircuitBreaker,
    VerifiedElasticController,
    VerifiedLeaseEntry,
    VerifiedRecoveryLatch,
    banker_decide,
)
from proofplane._fallback import (
    PyCircuitBreaker,
    PyElasticController,
    PyLeaseEntry,
    PyRecoveryLatch,
    py_banker_decide,
)

ROOT = Path(__file__).resolve().parent.parent
LIB_SO = ROOT / "build" / "libproofplane.so"
NATIVE_SO = next((ROOT / "python/proofplane").glob("_native*.so"))


def measure_ns(fn, iters: int = 200_000, rounds: int = 7) -> dict[str, float]:
    # Warmup
    fn(20_000)
    samples_ns: list[float] = []
    for _ in range(rounds):
        t0 = time.perf_counter_ns()
        fn(iters)
        dt = time.perf_counter_ns() - t0
        samples_ns.append(dt / iters)
    med = statistics.median(samples_ns)
    return {
        "median_ns": round(med, 1),
        "min_ns": round(min(samples_ns), 1),
        "mops_s": round(1000.0 / med, 2),
    }


def main() -> None:
    lib = ctypes.CDLL(str(LIB_SO))
    lib.pp_banker_decide.argtypes = [
        ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64,
        ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint8,
    ]
    lib.pp_banker_decide.restype = ctypes.c_uint8
    lib.pp_cb_allow.argtypes = [
        ctypes.c_uint8, ctypes.c_uint8, ctypes.c_uint16,
        ctypes.c_uint32, ctypes.c_uint64, ctypes.c_uint64,
    ]
    lib.pp_cb_allow.restype = ctypes.c_uint64

    cb_c = VerifiedCircuitBreaker(3, 30_000)
    cb_p = PyCircuitBreaker(3, 30_000)

    le_c = VerifiedLeaseEntry()
    le_p = PyLeaseEntry()

    ec_c = VerifiedElasticController(4, 4, 3, 2, 480, 550, 60_000)
    ec_p = PyElasticController(4, 4, 3, 2, 480, 550, 60_000)

    rl_c = VerifiedRecoveryLatch()
    rl_p = PyRecoveryLatch()

    def run_cb_cext(n: int) -> None:
        allow = cb_c.allow
        for _ in range(n):
            allow(10_000)

    def run_cb_ctypes(n: int) -> None:
        f = lib.pp_cb_allow
        for _ in range(n):
            f(0, 0, 0, 0, 0, 10_000)

    def run_cb_py(n: int) -> None:
        allow = cb_p.allow
        for _ in range(n):
            allow(10_000)

    def run_lease_cext(n: int) -> None:
        acq, sd, fd, rel = le_c.acquire, le_c.start_dma, le_c.finish_dma, le_c.release
        for _ in range(n // 4):
            acq(7, 1000, 5000)
            sd(7)
            rel(7)
            fd()

    def run_lease_py(n: int) -> None:
        acq, sd, fd, rel = le_p.acquire, le_p.start_dma, le_p.finish_dma, le_p.release
        for _ in range(n // 4):
            acq(7, 1000, 5000)
            sd(7)
            rel(7)
            fd()

    def run_banker_cext(n: int) -> None:
        f = banker_decide
        for _ in range(n):
            f(400, 100, 200, 1000, 4, 64, True)

    def run_banker_ctypes(n: int) -> None:
        f = lib.pp_banker_decide
        for _ in range(n):
            f(400, 100, 200, 1000, 4, 64, 1)

    def run_banker_py(n: int) -> None:
        f = py_banker_decide
        for _ in range(n):
            f(400, 100, 200, 1000, 4, 64, True)

    def run_elastic_cext(n: int) -> None:
        step = ec_c.step
        for _ in range(n):
            step(0.51, 5000, 2000, 100_000, 0)

    def run_elastic_py(n: int) -> None:
        step = ec_p.step
        for _ in range(n):
            step(0.51, 5000, 2000, 100_000, 0)

    def run_latch_cext(n: int) -> None:
        bp, mu, br, cr = rl_c.begin_pause, rl_c.mark_unregistered, rl_c.begin_resume, rl_c.commit_registered
        for _ in range(n // 4):
            bp()
            mu()
            _, g = br()
            cr(g)

    def run_latch_py(n: int) -> None:
        bp, mu, br, cr = rl_p.begin_pause, rl_p.mark_unregistered, rl_p.begin_resume, rl_p.commit_registered
        for _ in range(n // 4):
            bp()
            mu()
            _, g = br()
            cr(g)

    results = {
        "binary_sizes": {
            "libproofplane_so_bytes": LIB_SO.stat().st_size,
            "native_cext_so_bytes": NATIVE_SO.stat().st_size,
        },
        "benchmarks": {
            "CircuitBreaker.allow": {
                "lean4_cext": measure_ns(run_cb_cext),
                "lean4_ctypes": measure_ns(run_cb_ctypes),
                "pure_python": measure_ns(run_cb_py),
            },
            "LeaseEntry (acq+dma+rel+fin)": {
                "lean4_cext": measure_ns(run_lease_cext),
                "pure_python": measure_ns(run_lease_py),
            },
            "BankerGate.decide": {
                "lean4_cext": measure_ns(run_banker_cext),
                "lean4_ctypes": measure_ns(run_banker_ctypes),
                "pure_python": measure_ns(run_banker_py),
            },
            "ElasticController.step": {
                "lean4_cext": measure_ns(run_elastic_cext),
                "pure_python": measure_ns(run_elastic_py),
            },
            "RecoveryLatch (4-step cycle)": {
                "lean4_cext": measure_ns(run_latch_cext),
                "pure_python": measure_ns(run_latch_py),
            },
        },
    }

    for name, row in results["benchmarks"].items():
        row["speedup_vs_python"] = round(
            row["pure_python"]["median_ns"] / row["lean4_cext"]["median_ns"], 2
        )
        if "lean4_ctypes" in row:
            row["speedup_vs_ctypes"] = round(
                row["lean4_ctypes"]["median_ns"] / row["lean4_cext"]["median_ns"], 2
            )

    out_path = ROOT / "build/bench_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print(f"Binary footprint: libproofplane.so = {LIB_SO.stat().st_size:,} B | _native.so = {NATIVE_SO.stat().st_size:,} B")
    print(f"{'Automaton Operation':32s} | {'Lean4 C-Ext':>12s} | {'Lean4 ctypes':>12s} | {'Pure Python':>12s} | {'vs Python':>10s} | {'vs ctypes':>10s}")
    print("-" * 102)
    for name, row in results["benchmarks"].items():
        ce = f"{row['lean4_cext']['median_ns']:.1f} ns"
        ct = f"{row['lean4_ctypes']['median_ns']:.1f} ns" if "lean4_ctypes" in row else "-"
        py = f"{row['pure_python']['median_ns']:.1f} ns"
        sp = f"{row['speedup_vs_python']:.2f}x"
        sc = f"{row['speedup_vs_ctypes']:.2f}x" if "speedup_vs_ctypes" in row else "-"
        print(f"{name:32s} | {ce:>12s} | {ct:>12s} | {py:>12s} | {sp:>10s} | {sc:>10s}")


if __name__ == "__main__":
    main()
