# ProofPlane Cross-Engine Trophy Wall & Audit Evidence

This document catalogs every real, deduplicated P0/P1 control-plane bug discovered by **ProofPlane's Six Universal Laws (`A1–A6`)** across major open-source LLM serving engines, routers, KV-cache layers, and RDMA transfer engines — spanning **Python, Rust, C++, and Go** codebases.

Every finding passed ProofPlane's **5-Stage Zero-Hallucination Gate**:
1. Anchored to an exact Lean 4 Universal Law (`A1–A6`) and exact `commit SHA + file:line`.
2. Passed **Intent-Guard** (verified against upstream unit tests and inline design contracts; intentional behaviors discarded).
3. Deduplicated against all open & closed GitHub issues and PRs (`0` duplicates).
4. Backed by a concrete counterexample trace (and failing-before-fix CPU unit test for all filed PRs).

---

## Wave 1–2: Top-5 Serving Repositories (26 Filed Issues · 10 Own Fix PRs + 16 Community PRs · 0 Rejected)

| Repo | Issue / Ref | Linked Fix PR | Law(s) | Bug Summary |
|---|---|---|---|---|
| **vLLM** | `#76155` | Community PR | `A1` | Premature KV block release / reservation leak on async transfer error |
| **vLLM** | `#76156` | Community PR | `A1` | Unbalanced slot / block reference count under request abort |
| **vLLM** | `#76157` | Community PR | `A1` | KV connector abort path fails to release pinned GPU blocks |
| **vLLM** | `#76158` | Community PR | `A3` | Orphan reservation with unbounded TTL leaks KV capacity permanently |
| **vLLM** | `#76277` | **PR `#76278`** (9/9 green) | `A2` | Stale pre-outage `record_success` closes `OPEN` circuit breaker mid-outage |
| **vLLM** | `#76285` | **PR `#76287`** (8/8 green, 917 tests) | `A2`, `A1` | MoRIIO stale peer incarnation / premature free before RDMA ack |
| **vLLM-Ascend** | `#27432` | Community PR | `A1` | Pinned NPU KV block leak on transfer abort |
| **vLLM-Ascend** | `#27550` | **PR `#27551`** (pre-commit + DCO green, 187 tests) | `A3`, `A1` | MooncakeConnector unbounded retry / premature KV release during transfer |
| **LMCache** | `#7674` | Community PR | `A1` | Remote RDMA Write-After-Free: timeout frees staging buffer while DMA in-flight |
| **LMCache** | `#7675` | Community PR | `A6` | Boundary overflow / malformed size bypass in storage metadata path |
| **LMCache** | `#7676` | Community PR | `A4` | Pre-validation lease swap violates commit-before-release |
| **LMCache** | `#7677` | Community PR | `A1` | Refcount / lock underflow racing eviction |
| **LMCache** | `#7686` | **PR `#7687`** (4/4 green on `dev`, 62 tests) | `A3`, `A2` | Circuit breaker permanent lockout (no cooldown recovery) & half-open probe stampede |
| **SGLang** | `#60083` | Community PR | `A1` | RDMA buffer freed before asynchronous transfer completion |
| **SGLang** | `#60084` | Community PR | `A1` | In-flight transfer handle evicted prematurely under timeout |
| **SGLang** | `#60085` | Community PR | `A3` | Unbounded wait / missing cancellation on bootstrap timeout |
| **SGLang** | `#60086` | Community PR | `A6` | `[] -> None` wire boundary bypass skipping validation |
| **SGLang** | `#60207` | **PR `#60208`** (17 tests) | `A6`, `A1` | Duplicate bootstrap room collision & opposite-order P/D cross-tenant KV leak |
| **SGLang** | `#60209` | **PR `#60210`** (CI green, 24 Rust tests) | `A2`, `A6` | Rust gateway `OPEN` circuit breaker closed by delayed success + client disconnect tripping |
| **SGLang** | `#60415` | **PR `#60416`** (CI green, 116 Rust tests) | `A5` | Dropped DP load counters during worker state inheritance (`SGL-V43-3`) |
| **NVIDIA Dynamo** | `#21305` | Community PR | `A5` | Stale overload latch not recomputed on live threshold updates |
| **NVIDIA Dynamo** | `#21306` | Community PR | `A1` | KV block lease accounting leak on failed transfer path |
| **NVIDIA Dynamo** | `#21307` | Community PR | `A4` | Premature inflight counter decrement before transfer commit |
| **NVIDIA Dynamo** | `#21308` | **PR `#21329`** (all green) | `A1`, `A2` | Plain-dict lock eviction racing queued waiters / stale worker incarnation |
| **NVIDIA Dynamo** | `#21330` | **PR `#21332`** (all green, 233 tests) | `A6` | Client 4xx errors falsely trip infrastructure circuit breaker |
| **NVIDIA Dynamo** | `#21331` | **PR `#21333`** (all green, 48 tests) | `A4`, `A3` | Sleep/wake clears recovery flag before `register_endpoint_instance()` commits -> permanent zombie worker |

---

## Wave 3: Generalization Audit on Unseen C++ & Go Serving Infrastructure (Zero-Shot Six-Law Transfer · 14 Filed Issues · 14 Own Fix PRs)

### `kvcache-ai/Mooncake` (C++ RDMA Transfer Engine & HA Metadata Store — `@ 12227d2597e694f5`, 4 Bugs, 4 CI-Green Fix PRs, 0 Duplicates)

| ID | Issue / PR | Sev | Law(s) | Exact Location | Root Cause & Concrete Counterexample |
|---|---|---|---|---|---|
| **MC-1** | `#6768` / **PR `#6769`** | **P0** | `A1`, `A2`, `A3` | `tent/src/transport/rdma/workers.cpp:583-596,632-640,1039-1068,1574-1575`; `rdma_transport.cpp:518-530` | Cross-lane `inflight_slice_set` raw-pointer **slab UAF** when Worker B polls CQE and `freeSubBatch` frees slab `P` while Worker A iterates `inflight_slice_set`; plus **deterministic ABA timeout loss** (`asyncPostSend` inserts reused `P` for Slice 2 before `drainReclaimed` erases stale `P` from Slice 1 -> permanent hang). |
| **MC-2** | `#6770` / **PR `#6771`** | **P0** | `A4`, `A1` | `mooncake-store/src/master_service.cpp:7335-7381,7429-7475,10774-10824,4391-4405` | `UpsertStart` Cases B & C + `DiscardExpiredProcessingReplicas` skip HA OpLog `OpType::REMOVE` when `had_complete_replica == false`, returning physical addresses to the allocator while `K1` stays live in OpLog/standby -> cross-key memory aliasing & **permanent HA standby promotion failure (`INVALID_PARAMS` overlapping memory descriptors)**. |
| **MC-3** | `#6772` / **PR `#6773`** | **P0/P1** | `A2`, `A3` | `mooncake-store/src/ha/leadership/master_service_supervisor.cpp:605-624`; `redis_leader_coordinator.cpp:420-459,610-644` | `release_term` omits `renewal->Stop()`, racing `RedisLeaderCoordinator::ReleaseLeadership` across its unlocked `thread_to_join.join()` window -> orphan `renew_thread_` retains Term-1 `renew_owner_token_`, **permanently wedging the master across all future leadership terms** and leaking Redis leases for `lease_ttl_sec`. |
| **MC-4** | `#6774` / **PR `#6775`** | **P1** | `A1`, `A6`, `A3` | `tent/src/transport/rdma/endpoint_store.cpp:263,300-326`; `rdma_transport.cpp:187` | Dangling `std::list` iterator **heap UAF / double-erase** in TENT `SIEVEEndpointStore::evictOne()` when `fifo_list_.size() == 1` (`hand_ = --fifo_list_.end()` aliases erased `o`; legacy TE fixed in `#767`, TENT missed) + unvalidated `endpoint_store_cap == 0` write-locked infinite spinloop. |

### `llm-d/llm-d-router` (`llm-d-inference-scheduler`, Go Distributed Router & KV-Cache Index — `@ ea0c8d2a322856cf`, 5 Bugs, 5 CI-Green Fix PRs, 0 Duplicates)

| ID | Issue / PR | Sev | Law(s) | Exact Location | Root Cause & Concrete Counterexample |
|---|---|---|---|---|---|
| **LLMD-1** | `#5775` / **PR `#5776`** | **P0** | `A4`, `A2`, `A6` | `pkg/epp/flowcontrol/registry/registry.go:293-300,327-393,509-511`; `registry_helpers.go:215-216`; `leasing.go:57-64` | Publish-before-pin race + `ApplyDesiredPriorities` TOCTOU + wrong-epoch band unpin corrupts `bandState.leaseCount` to `-1`, causing active band deletion and an **unrecovered nil-interface panic crashing EPP**. |
| **LLMD-2** | `#5777` / **PR `#5778`** | **P1** | `A2`, `A3` | `pkg/kvevents/zmq_subscriber.go:243-260,474-506` | On sequence-reset engine restart with 3-element live frames (`batchPublisherID == nil`), stale Epoch-1 `z.publisherID` is never cleared -> **permanent snapshot recovery lockout** rejecting Epoch-2 snapshots for pod lifetime. |
| **LLMD-3** | `#5779` / **PR `#5780`** | **P1** | `A6` | `pkg/epp/framework/plugins/scheduling/scorer/contextlengthaware/context_length_aware.go:291-293,377-384`; `parsers/openai/openai.go:952-956` | Signed 64-bit `int` overflow on valid `max_tokens` (`2^63-1024`) wraps `contextLength` negative -> **negative scores & inverted short/long pod routing**; plus unchecked negative `max_completion_tokens` bypassing `ContextLengthAware.Filter`. |
| **LLMD-4** | `#5781` / **PR `#5782`** | **P1** | `A4`, `A1` | `pkg/kvcache/kvblock/cost_aware_memory.go:132-149,261-282` | `m.data.Set` before `m.addKeyIndex` races Ristretto `OnReject`/`OnEvict` + ignores `Set() == false` drops -> **unbounded `keyIndex` memory leak** defeating cache cost bound. |
| **LLMD-5** | `#5787` / **PR `#5788`** | **P1** | `A4`, `A3` | `pkg/coordinator/steps/asyncbroker/wait.go:84-130`; `broker.go:560-573` | `register()` unlocks global `w.mu` before `Subscribe` -> concurrent waiters return `err == nil` on an **unsubscribed channel** if Waiter 1 fails; `cleanup()` holds global `w.mu` across 5s `Unsubscribe` I/O -> **replica-wide wake-up freeze**. |

### `NVIDIA/TensorRT-LLM` (Python + C++ Disaggregated Serving & Cache Transceiver — `@ 7f2f43b77a41f75d`, 5 Bugs, 5 Own Fix PRs, 0 Duplicates)

| ID | Issue / PR | Sev | Law(s) | Exact Location | Root Cause & Concrete Counterexample |
|---|---|---|---|---|---|
| **TRT-1** | `#24487` / **PR `#24488`** | **P0** | `A4`, `A3`, `A1` | `tensorrt_llm/_torch/pyexecutor/py_executor.py:8780-8851`; `coordinator.py:304-309,1506-1510` | Packed Attention-DP loop-head sync (`enable_packed_sync=True`) omits `has_local_retiring_gen_receives` from `extra_ints` and skips `handle_errors_synced()` whenever `any_error == False`: **Mode A** (`A4`): shutdown/sleep/hot-reload fires mid-RDMA while `ranks[1]` still has retiring GEN receives; **Mode B** (`A3`): once latched `True` alongside an error, `_fleet_has_retiring_gen_receives` stays latched forever -> permanent `shutdown()` & drain deadlock! *(Reproduced live on exact repo code.)* |
| **TRT-2** | `#24489` / **PR `#24490`** | **P1** | `A3`, `A1` | `tensorrt_llm/serve/openai_server.py:3926-3944`; `postprocess_handlers.py:1072-1097` | `merge_generators()` polls `while not all(finished) or not result_queue.empty(): await result_queue.get()` with no sentinel -> when producers exit after an empty final step, `result_queue.get()` **deadlocks forever**; plus missing `try/finally` leaks uncancelled producer tasks on client disconnect. *(Reproduced live on exact repo code.)* |
| **TRT-3** | `#24491` / **PR `#24492`** | **P0** | `A3`, `A6` | `cpp/tensorrt_llm/batch_manager/dataTransceiver.cpp:498-528,850-925` | Single responder thread `CacheSender::Impl::response()` enters unbounded `mSenderCv.wait()` for a specific `reqId` on any orphaned, late, or duplicate non-arbitrary `RequestInfo` (and pre-`sendAsync` `cancelRequest` refuses to record `mCancelledRequests`) -> **permanently deadlocks the entire context worker** across all unrelated tenants. |
| **TRT-4** | `#24493` / **PR `#24494`** | **P0/P1** | `A4`, `A1` | `cpp/tensorrt_llm/executor/cache_transmission/mooncake_utils/transferAgent.{h,cpp}:50-167,468-525` | `MooncakeTransferStatus::wait()` returns `kFAILURE` on first failed task while sibling tasks are still `STATUS_PENDING` -> KV pages freed mid-RDMA (`A4`); plus 4 distinct code paths systematically leak 1,024-slot Mooncake `batchId`s (`submitTransferRequests` throw, `wait` failure, `isCompleted` failure, timeout/cancel with missing destructor). |
| **TRT-5** | `#24495` / **PR `#24496`** | **P1** | `A3` | `cpp/tensorrt_llm/batch_manager/dataTransceiver.cpp:1541-1549,1717-1725` | `CacheReceiver::Impl::~Impl()` sets `asyncResource->mTerminate = true` and calls `notify_all()` **without locking `mMtxForQueue`** (unlike `CacheSender::Impl::terminate` in the same file) -> classic lost-wakeup permanent destructor deadlock on `future.get()`. |

### Summary of Intent-Guard & Dedup Precision Across Wave 3

During the Wave-3 out-of-sample audit across TensorRT-LLM, Mooncake, and llm-d, ProofPlane's **Intent-Guard + Upstream Dedup gate** explicitly filtered out **7 additional candidates** (preventing false positives and duplicates):
- **5 upstream duplicates filtered**: TensorRT-LLM malformed notification (`PR #23669`), UCX ZMQ REP isolation (`PR #23820`), `DisaggClusterManager` watch batch (`#19551`/`PR #19584`), Mooncake `_pending_membership` (`PR #6013`), and llm-d `latencypredictorclient/coalescer.go` (`PR #4702`).
- **2 Intent-Guard / false-positive refutations**: TensorRT-LLM `Router.fetch_live_servers` empty-metadata `ValueError` (explicitly asserted by `test_router.py:1769`) and `UcxConnection` callback lifetime (verified mutex-protected inside `rapidsai/ucxx`).
