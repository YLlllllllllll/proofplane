# ProofPlane

> **Six Universal Laws of Distributed AI Serving — Proved in Lean 4 (`0 sorryAx`, 92 Theorems, Bit-Level C-ABI Refinement & Arbitrary-Trace `Star` Safety), Compiled to a 13.9 KB Zero-Dependency Native Core (2.5–3.7 ns C99/Rust FFI · 24–63 ns CPython C-Ext, up to 20×–308× Faster Than Pure Python), and Validated With 40 Real P0/P1 Bugs Across 8 Serving Engines in 4 Languages.**

[![Lean 4.37.1](https://img.shields.io/badge/Lean_4-v4.37.1_(92_Theorems)-blue)](LEDGER.md)
[![Sorry Count](https://img.shields.io/badge/sorryAx-0-brightgreen)](lean/ProofPlane/AxiomAudit.lean)
[![Core Footprint](https://img.shields.io/badge/libproofplane.so-13.9_KB_static_(2.5--3.7ns)-brightgreen)](#benchmarks)
[![DRT Fuzzing](https://img.shields.io/badge/Cedar_DRT-1%2C000%2C000_checks_(0_diffs)-brightgreen)](#verification-and-trust-boundary)
[![IronSpec Mutation](https://img.shields.io/badge/IronSpec%2B%2B_Mutation-100%25_(30%2F30)-brightgreen)](#verification-and-trust-boundary)
[![Trophy Wall](https://img.shields.io/badge/Trophy_Wall-40_Bugs_/_24_Own_PRs_/_8_Engines-red)](docs/AUDIT_TROPHY_WALL.md)
[![License](https://img.shields.io/badge/License-Apache_2.0-lightgrey)](LICENSE)

---

## Why ProofPlane?

Modern disaggregated and elastic LLM serving systems (`vLLM`, `SGLang`, `NVIDIA Dynamo`, `LMCache`, `vLLM-Ascend`, `TensorRT-LLM`, `Mooncake`, `llm-d`) are increasingly broken not by GPU/NPU kernels, but by **asynchronous control-plane state-machine failures**: remote RDMA write-after-free on timeout, slab-reuse ABA hangs, stale pre-outage callbacks closing open circuit breakers, opposite-order room collisions leaking cross-tenant KV cache, lost workers after transient discovery errors, and elastic P↔D oscillation collapses.

Existing approaches force an impossible choice: rewrite 500K-LoC engines into a proof dialect (`Verus`/`Anvil`/`Grove`), or run ungrounded LLM bug hunters with high hallucination rates and zero runtime protection.

**ProofPlane solves this with Dimensional Compression + Negative-Overhead Verification:**
1. **Six Orthogonal Universal Laws (`A1–A6`) in Lean 4** — formally proving that 30 production serving contracts and **40 real bugs across 8 serving repositories (Python, Rust, C++, Go)** compress without loss onto six universal invariants, backed by **exact bit-level C-ABI refinement (`Refinement.lean`, R1–R6)** and **arbitrary-length multi-subsystem `Star` trace safety (`DistributedTrace.lean`)**.
2. **Zero-Dependency 2.5–63 ns Native Shields** — Lean 4.37.1 compiles five reusable stateful automata directly into:
   - **`build/libproofplane.so` (`13,928 B`, statically linked, zero `libleanshared.so` and zero `libc`!)** — **`2.52–3.70 ns/op` (`270–397 Mops/s`, 43×–308× faster than Python)** via pure C99 or our verified **`no_std` Rust crate (`rust/proofplane-rs`, compiled & tested under `rustc 1.100.1`)**.
   - **`python/proofplane/_native*.so` (`34,600 B`, CPython `METH_FASTCALL`)** — **`24.3–63.4 ns/op` (`4.39×–20.05×` faster than unverified Python, `15.7×–18.7×` faster than `ctypes`)**.
3. **Neuro-Symbolic Auditor + Intent-Guard (`skills/proofplane-audit`)** — zero-shot transferred our frozen Six Laws to 3 unseen multi-language engines (`TensorRT-LLM`, `Mooncake`, `llm-d`), discovering **14 additional zero-duplicate P0/P1 bugs** requiring **zero new laws** and achieving **100% F1 / 0% FPR** on our 42-case ablation corpus.

---

## The Six Universal Laws (`lean/ProofPlane/Laws.lean`)

| Law | Mathematical Invariant | Verified Automaton | Real Bug Classes Eliminated |
|---|---|---|---|
| **A1 · Affine Resource Conservation** | Unique linear owner; `in_flight > 0` strictly blocks physical free; every abort/timeout path reaches `Released`. | `VerifiedLeaseTable`, `VerifiedBankerGate` | RDMA Write-After-Free (`LMCache #7674`, `Mooncake MC-1/MC-4`), KV/batchId leaks (`vLLM #76155–76157`, `TRT-4`), `keyIndex` leaks (`LLMD-4`). |
| **A2 · Monotone Epoch Separation** | Monotone `epoch` on every async callback, probe, or session; `msg.epoch < cur.epoch` is a strict no-op. | `VerifiedCircuitBreaker`, `VerifiedRecoveryLatch` | Stale completions closing `OPEN` breaker (`vLLM #76277`, `SGLang #60209`), orphan leader thread wedge (`MC-3`), stale snapshot lockout (`LLMD-2`). |
| **A3 · Bounded Liveness (Ranking Fn)** | Explicit `Nat` ranking functions prove bounded convergence; empty healthy clusters always progress (`emptyBypass`). | `VerifiedCircuitBreaker`, `VerifiedBankerGate`, `VerifiedLeaseTable` | Permanent breaker lockout (`LMCache #7686`), single-thread `CacheSender` & `merge_generators` deadlocks (`TRT-2/3/5`), empty-cluster deadlock. |
| **A4 · Commit-Before-Release** | Recovery latches, OpLog/drain fences, and subscriptions never release before external commit succeeds. | `VerifiedRecoveryLatch`, `VerifiedElasticController` | Zombie worker on etcd/NATS error (`Dynamo #21331`), HA standby OpLog corruption (`MC-2`), ADP packed-sync RDMA race (`TRT-1`), FlowRegistry panic (`LLMD-1`). |
| **A5 · Lyapunov Hysteresis & Floors** | Strict deadband (`expandMax < reclaimMin`) proves universal mutual exclusion; hard floors & worker conservation (`nP + nD = N`). | `VerifiedElasticController` | Elastic P↔D oscillation, decode-floor collapse, stale overload latches (`Dynamo #21305`), dropped DP counters (`SGL-V43-3`). |
| **A6 · Total Boundary & Adversarial Isolation** | Total fail-closed FFI/wire sanitizers (`NaN`/`±Inf`/negative/overflow/4xx-exempt) + dual-node reorder fail-closed isolation. | All 5 Automata + `Network.lean` | Opposite-order cross-tenant KV leak (`SGLang #60207/#60208`), 4xx tripping breaker (`Dynamo #21330`), signed `int64` routing inversion (`LLMD-3`). |

---

## Quickstart (Lean 4 + C99 + Python + Rust)

```bash
# 1. Full build: Lean 4 (92 theorems, 0 sorryAx) + 13.9 KB libproofplane.so + 34.6 KB Python C-Ext + C99 & Python tests
make all

# 2. Run 1,000,000 three-way Cedar-DRT checks & 30-mutant IronSpec++ suite
make drt && make mutation

# 3. Reproduce all microbenchmarks, 64-accelerator E2E chaos eval, 4-way ablation & paper figures
make figures
```

```python
from proofplane import (
    VerifiedCircuitBreaker,
    VerifiedLeaseTable,
    VerifiedBankerGate,
    VerifiedElasticController,
    VerifiedRecoveryLatch,
)

# 1. Epoch-guarded, 4xx-immune, bounded-cooldown circuit breaker (46 ns in Python / 3.65 ns in C99/Rust)
cb = VerifiedCircuitBreaker(max_failures=3, cooldown_ms=30_000)
allowed, epoch = cb.allow(now_ms=1_000)
cb.record_failure(epoch, False, 1_010)  # 4xx / client cancel -> strictly ignored (Law A6)

# 2. Affine RDMA/KV lease table preventing Write-After-Free & cross-tenant collisions (24 ns / 2.60 ns)
leases = VerifiedLeaseTable()
granted, poisoned = leases.acquire(room_id=42, owner_id=7, now_ms=1_000, ttl_ms=5_000)
leases.start_dma(42, caller_id=7)
assert leases.expire_sweep(now_ms=10_000) == []   # Refuses free while DMA in-flight (Law A1)!
assert leases.finish_dma(42) is True              # Safely freed once NIC DMA drains to 0!

# 3. Deadlock-free, UInt64-overflow-proof admission gate (63 ns / 3.70 ns)
gate = VerifiedBankerGate(max_slots=64)
assert gate.can_admit(used_kv=0, pending_kv=0, need_kv=10**12, safe_cap=1000, inflight=0)
```

---

## Benchmarks & End-to-End Evaluation

### 1. Negative-Overhead Microbenchmarks (Linux x86\_64, GCC 12.2 `-O3`, Python 3.11.2, Lean 4.37.1)

| Verified Automaton Operation | **C99 / Rust FFI (`13.9 KB`)** | **CPython C-Ext (`34.6 KB`)** | `ctypes` | Pure Python | **C-Ext vs Py** | **C99 vs Py** |
|---|---:|---:|---:|---:|---:|---:|
| `CircuitBreaker.allow` | **`3.65 ns`** (`274 Mops/s`) | **`46.0 ns`** (`21.8 Mops/s`) | `860.7 ns` | `210.1 ns` | **`4.57×`** | **`57.6×`** |
| `LeaseEntry` (4-op DMA cycle / op) | **`2.60 ns`** (`384 Mops/s`) | **`24.3 ns`** (`41.1 Mops/s`) | — | `192.1 ns` | **`7.91×`** | **`73.9×`** |
| `BankerGate.decide` | **`3.70 ns`** (`270 Mops/s`) | **`63.4 ns`** (`15.8 Mops/s`) | `995.5 ns` | `1,141.4 ns` | **`18.00×`** | **`308.5×`** |
| `ElasticController.step` | **`3.53 ns`** (`283 Mops/s`) | **`54.3 ns`** (`18.4 Mops/s`) | — | `1,088.8 ns` | **`20.05×`** | **`308.4×`** |
| `RecoveryLatch` (4-step cycle / op) | **`2.52 ns`** (`397 Mops/s`) | **`24.8 ns`** (`40.4 Mops/s`) | — | `108.9 ns` | **`4.39×`** | **`43.2×`** |

### 2. End-to-End 64-Accelerator Disaggregated Chaos Evaluation (`tests/eval_e2e_cluster.py`, 5 seeds × 600 s)

| Control-Plane Policy | SLO-Goodput | SLO Attainment | TTFT P99 | TPOT P99 | KV Preemptions | **P0 Violations** | Live Shield CPU |
|---|---:|---:|---:|---:|---:|---:|---:|
| Unshielded Aggressive (88% KV + Elastic) | `1,306 tok/s` | `9.9%` | `49,755 ms` | `70.3 ms` | `16,148` | `512.2` | — |
| Unshielded Conservative (55% Static Cap) | `6,737 tok/s` | `50.1%` | `52.6 ms` | `15.5 ms` | `0.0` | `295.0` | — |
| **ProofPlane Shielded (Live `_native.so`)** | **`11,683 tok/s (+73.4%)`** | **`86.2%`** | **`1,059 ms`** | **`16.8 ms`** | **`0.0`** | **`0.0 (ZERO)`** | **`14.3 ms (0.0024%)`** |

---

## Cross-Engine Trophy Wall (40 Verified Bugs · 8 Serving Engines · 4 Languages)

See [`docs/AUDIT_TROPHY_WALL.md`](docs/AUDIT_TROPHY_WALL.md) for exact commit SHAs, line numbers, counterexample traces, and Intent-Guard exclusions:

| Wave | Repository | Language | Bugs (`A1..A6`) | Upstream Status / Evidence |
|---|---|---|---|---|
| Wave 1–2 | **vLLM** | Python/C++ | **6** (`A1:3, A2:2, A3:1`) | `#76155–#76158, #76277, #76285` · **2 green PRs (`#76278, #76287`)** |
| Wave 1–2 | **vLLM-Ascend** | Python | **2** (`A1:1, A3:1`) | `#27432, #27550` · **1 green PR (`#27551`)** |
| Wave 1–2 | **LMCache** | Python/C++ | **5** (`A1:2, A3:1, A4:1, A6:1`) | `#7674–#7677, #7686` · **1 green PR (`#7687`)** |
| Wave 1–2 | **SGLang** | Python/Rust | **7** (`A1:2, A2:1, A3:1, A5:1, A6:2`) | `#60083–#60086, #60207, #60209, #60415` · **3 PRs (`#60208, #60210, #60416`)** + 4 comm. PRs |
| Wave 1–2 | **NVIDIA Dynamo** | Rust/Python | **6** (`A1:2, A4:2, A5:1, A6:1`) | `#21305–#21308, #21330, #21331` · **3 green PRs (`#21329, #21332, #21333`)** + 3 comm. PRs |
| **Wave 3*** | **NVIDIA TensorRT-LLM** | Python/C++ | **5** (`A3:3, A4:2`) | `#24487–#24495` · **5 own PRs (`#24488, #24490, #24492, #24494, #24496`)** |
| **Wave 3*** | **kvcache-ai/Mooncake** | C++ | **4** (`A1:2, A2:1, A4:1`) | `#6768–#6774` · **4 green PRs (`#6769, #6771, #6773, #6775`)** |
| **Wave 3*** | **llm-d/llm-d-router** | Go | **5** (`A1:1, A2:1, A4:2, A6:1`) | `#5775–#5787` · **5 green PRs (`#5776, #5778, #5780, #5782, #5788`)** |

*\*Wave 3 repositories were audited zero-shot **after** freezing Laws `A1–A6`, validating 100% out-of-sample transfer with zero new laws.*

---

## Repository Layout & Deliverables

- [`lean/ProofPlane/`](lean/ProofPlane/) — Complete Lean 4.37.1 theory (2,846 LoC, 92 theorems, `0 sorryAx`): `Laws.lean`, `Network.lean`, `Automata/*.lean`, `GlobalMeta.lean`, `Reduction.lean`, `ExportABI.lean`, `Refinement.lean`, `DistributedTrace.lean`, `AxiomAudit.lean`.
- [`csrc/`](csrc/) — Zero-dep native build (`build_native.sh`), `proofplane.h`, `_native_py.c`, `test_c_api.c`, `bench_c99.c`.
- [`rust/proofplane-rs/`](rust/proofplane-rs/) — Safe, zero-allocation `no_std`-compatible Rust FFI crate wrapping `libproofplane.so`.
- [`python/proofplane/`](python/proofplane/) — Python SDK, `DecisionBlackBox` / `TraceCertifier`, and CLI (`proofplane info | trophy | certify`).
- [`tests/`](tests/) — Unit tests (`test_automata.py`), 1,000,000-check 3-way Cedar DRT (`test_drt_fuzz.py`), 30-mutant IronSpec++ suite (`test_spec_mutation.py`), microbenchmarks (`bench_50ns.py`), E2E cluster chaos benchmark (`eval_e2e_cluster.py`), and 4-way ablation (`eval_ablation.py`).
- [`paper/`](paper/) — Complete SOSP/OSDI/PLDI LaTeX manuscript (`main.tex`), reproducible figure generator (`generate_figures.py`), and 4 camera-ready PDF/PNG figures (`paper/figs/`).
- [`playground/index.html`](playground/index.html) — Self-contained interactive 7-scenario chaos replay playground (Python, Rust, C++, Go).
- [`skills/proofplane-audit/SKILL.md`](skills/proofplane-audit/SKILL.md) — Reusable AI coding-agent skill for auditing any serving repo.
- [`LEDGER.md`](LEDGER.md) — Explicit Assurance Lanes, TCB boundary, and modeling simplifications.
