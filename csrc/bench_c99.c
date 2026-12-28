/*
 * ProofPlane v5.1 — Pure C99 Direct FFI Microbenchmark
 * Measures raw native latency of Lean 4.37.1 compiled libproofplane.so symbols
 * without Python/ctypes/C-API interpreter overhead (representative of Rust/C++/Go FFI).
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "proofplane.h"

#define ROUNDS 7
#define ITERS  2000000

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static double median(double *arr, int n) {
    qsort(arr, (size_t)n, sizeof(double), cmp_double);
    return arr[n / 2];
}

static volatile uint64_t g_sink = 0;

static double bench_cb_allow(void) {
    double samples[ROUNDS];
    uint64_t acc = 0;
    for (int r = 0; r < ROUNDS; r++) {
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            uint64_t w = pp_cb_allow((uint8_t)(i & 1), 0, 3, (uint32_t)i, 1000ULL, (uint64_t)(900 + (i & 255)));
            acc ^= w;
        }
        uint64_t dt = now_ns() - t0;
        samples[r] = (double)dt / (double)ITERS;
    }
    g_sink ^= acc;
    return median(samples, ROUNDS);
}

static double bench_lease_4op_per_op(void) {
    double samples[ROUNDS];
    uint64_t acc = 0;
    int cycles = ITERS / 4;
    for (int r = 0; r < ROUNDS; r++) {
        uint64_t t0 = now_ns();
        for (int i = 0; i < cycles; i++) {
            uint32_t own = (uint32_t)(i + 1);
            uint64_t w1 = pp_lease_acquire(0, 0, 0, own);
            uint64_t w2 = pp_lease_start_dma(pp_lease_phase(w1), pp_lease_inflight(w1), pp_lease_owner(w1), own);
            uint64_t w3 = pp_lease_release(pp_lease_phase(w2), pp_lease_inflight(w2), pp_lease_owner(w2), own);
            uint64_t w4 = pp_lease_finish_dma(pp_lease_phase(w3), pp_lease_inflight(w3), pp_lease_owner(w3));
            acc ^= w4;
        }
        uint64_t dt = now_ns() - t0;
        samples[r] = (double)dt / (double)(cycles * 4);
    }
    g_sink ^= acc;
    return median(samples, ROUNDS);
}

static double bench_banker_decide(void) {
    double samples[ROUNDS];
    uint64_t acc = 0;
    for (int r = 0; r < ROUNDS; r++) {
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            uint8_t d = pp_banker_decide(400000ULL + (uint64_t)(i & 1023), 120000ULL, 16384ULL,
                                         800000ULL, (uint32_t)(i & 63), 128U, 1U);
            acc += d;
        }
        uint64_t dt = now_ns() - t0;
        samples[r] = (double)dt / (double)ITERS;
    }
    g_sink ^= acc;
    return median(samples, ROUNDS);
}

static double bench_elastic_step(void) {
    double samples[ROUNDS];
    uint64_t acc = 0;
    for (int r = 0; r < ROUNDS; r++) {
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) {
            uint64_t w = pp_elastic_step(32, 32, 24, 16, 0, (uint32_t)(400 + (i & 511)),
                                         600, 800, 5000ULL, 1000ULL, 0ULL, (uint64_t)(10000 + i));
            acc ^= w;
        }
        uint64_t dt = now_ns() - t0;
        samples[r] = (double)dt / (double)ITERS;
    }
    g_sink ^= acc;
    return median(samples, ROUNDS);
}

static double bench_latch_4op_per_op(void) {
    double samples[ROUNDS];
    uint64_t acc = 0;
    int cycles = ITERS / 4;
    for (int r = 0; r < ROUNDS; r++) {
        uint64_t t0 = now_ns();
        for (int i = 0; i < cycles; i++) {
            uint64_t w1 = pp_latch_begin_pause(0, (uint32_t)i);
            uint64_t w2 = pp_latch_mark_unregistered(pp_latch_phase(w1), pp_latch_rej(w1), pp_latch_gen(w1));
            uint64_t w3 = pp_latch_begin_resume(pp_latch_phase(w2), pp_latch_unreg(w2), pp_latch_rej(w2), pp_latch_gen(w2));
            uint64_t w4 = pp_latch_commit_registered(pp_latch_phase(w3), pp_latch_unreg(w3), pp_latch_rej(w3),
                                                     pp_latch_gen(w3), pp_latch_gen(w3));
            acc ^= w4;
        }
        uint64_t dt = now_ns() - t0;
        samples[r] = (double)dt / (double)(cycles * 4);
    }
    g_sink ^= acc;
    return median(samples, ROUNDS);
}

int main(int argc, char **argv) {
    /* Warmup */
    (void)bench_banker_decide();

    double ns_cb      = bench_cb_allow();
    double ns_lease   = bench_lease_4op_per_op();
    double ns_banker  = bench_banker_decide();
    double ns_elastic = bench_elastic_step();
    double ns_latch   = bench_latch_4op_per_op();

    printf("=== ProofPlane C99 Direct FFI Microbenchmark (7 rounds x %d ops) ===\n", ITERS);
    printf("  CircuitBreaker.allow : %6.2f ns/op  (%6.1f Mops/s)\n", ns_cb, 1000.0 / ns_cb);
    printf("  LeaseEntry (4-op/op) : %6.2f ns/op  (%6.1f Mops/s)\n", ns_lease, 1000.0 / ns_lease);
    printf("  BankerGate.decide    : %6.2f ns/op  (%6.1f Mops/s)\n", ns_banker, 1000.0 / ns_banker);
    printf("  ElasticController    : %6.2f ns/op  (%6.1f Mops/s)\n", ns_elastic, 1000.0 / ns_elastic);
    printf("  RecoveryLatch (4-op) : %6.2f ns/op  (%6.1f Mops/s)\n", ns_latch, 1000.0 / ns_latch);

    if (argc > 1) {
        FILE *fp = fopen(argv[1], "w");
        if (!fp) {
            perror("fopen");
            return 1;
        }
        fprintf(fp,
            "{\n"
            "  \"rounds\": %d,\n"
            "  \"iters_per_round\": %d,\n"
            "  \"c99_native_ns\": {\n"
            "    \"CircuitBreaker.allow\": %.3f,\n"
            "    \"LeaseEntry.dma_4op\": %.3f,\n"
            "    \"BankerGate.decide\": %.3f,\n"
            "    \"ElasticController.step\": %.3f,\n"
            "    \"RecoveryLatch.4op\": %.3f\n"
            "  },\n"
            "  \"c99_native_mops\": {\n"
            "    \"CircuitBreaker.allow\": %.2f,\n"
            "    \"LeaseEntry.dma_4op\": %.2f,\n"
            "    \"BankerGate.decide\": %.2f,\n"
            "    \"ElasticController.step\": %.2f,\n"
            "    \"RecoveryLatch.4op\": %.2f\n"
            "  }\n"
            "}\n",
            ROUNDS, ITERS,
            ns_cb, ns_lease, ns_banker, ns_elastic, ns_latch,
            1000.0 / ns_cb, 1000.0 / ns_lease, 1000.0 / ns_banker,
            1000.0 / ns_elastic, 1000.0 / ns_latch);
        fclose(fp);
    }
    return 0;
}
