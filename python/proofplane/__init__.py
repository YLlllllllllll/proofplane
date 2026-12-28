"""ProofPlane v5.1 — Six Universal Laws of Distributed Serving.

Proved in Lean 4 (0 sorryAx, 0 custom axioms, bit-level C-ABI refinement & Star
arbitrary-trace safety), compiled to a 13.9 KB zero-dependency C99/Rust library
(2.5–3.7 ns/op) and a 34.6 KB CPython METH_FASTCALL extension (24–63 ns/op).
"""

from __future__ import annotations

from enum import IntEnum
from typing import Any

from proofplane import _native
from proofplane._native import (
    VerifiedCircuitBreaker,
    VerifiedElasticController,
    VerifiedLeaseEntry,
    VerifiedRecoveryLatch,
    banker_decide,
    boundary_allow_hop,
)
from proofplane.blackbox import DecisionBlackBox, TraceCertifier

__version__ = "5.1.0"
BACKEND = "lean4_c_ext"


class BreakerPhase(IntEnum):
    CLOSED = 0
    OPEN = 1
    HALF_OPEN = 2


class LeasePhase(IntEnum):
    FREE = 0
    ACTIVE = 1
    DRAINING = 2
    FAILED = 3
    CONCLUDED = 4


class BankerDecision(IntEnum):
    ADMIT_NORMAL = 0
    ADMIT_EMPTY_BYPASS = 1
    DENY_SCRAPE = 2
    DENY_SLOTS = 3
    DENY_KV = 4

    @property
    def admitted(self) -> bool:
        return self in (BankerDecision.ADMIT_NORMAL, BankerDecision.ADMIT_EMPTY_BYPASS)


class ElasticAction(IntEnum):
    HOLD = 0
    EXPAND_P = 1
    RECLAIM_D = 2


class ResumeAction(IntEnum):
    ALREADY_SERVING = 0
    RESUME_ENGINE_AND_REGISTER = 1
    REGISTER_ONLY = 2


class VerifiedBankerGate:
    """Thin stateful convenience wrapper around Lean-4-compiled `banker_decide`."""

    __slots__ = ("max_slots",)

    def __init__(self, max_slots: int = 256) -> None:
        self.max_slots = max(0, int(max_slots))

    def decide(
        self,
        used_kv: int,
        pending_kv: int,
        need_kv: int,
        safe_cap: int,
        inflight: int,
        scrape_ok: bool = True,
        max_slots: int | None = None,
    ) -> BankerDecision:
        slots = self.max_slots if max_slots is None else max_slots
        code = banker_decide(
            used_kv, pending_kv, need_kv, safe_cap, inflight, slots, scrape_ok
        )
        return BankerDecision(code)

    def can_admit(
        self,
        used_kv: int,
        pending_kv: int,
        need_kv: int,
        safe_cap: int,
        inflight: int,
        scrape_ok: bool = True,
        max_slots: int | None = None,
    ) -> bool:
        slots = self.max_slots if max_slots is None else max_slots
        return banker_decide(
            used_kv, pending_kv, need_kv, safe_cap, inflight, slots, scrape_ok
        ) <= 1


class VerifiedLeaseTable:
    """Multi-key affine KV/RDMA/Room lease table backed by Lean 4 `VerifiedLeaseEntry`."""

    __slots__ = ("_entries",)

    def __init__(self) -> None:
        self._entries: dict[Any, VerifiedLeaseEntry] = {}

    def acquire(
        self, key: Any, owner_id: int, now_ms: int, ttl_ms: int = 300_000
    ) -> tuple[bool, bool]:
        entry = self._entries.get(key)
        if entry is None:
            entry = VerifiedLeaseEntry()
            self._entries[key] = entry
        return entry.acquire(owner_id, now_ms, ttl_ms)

    def start_dma(self, key: Any, caller_id: int) -> bool:
        entry = self._entries.get(key)
        return False if entry is None else entry.start_dma(caller_id)

    def finish_dma(self, key: Any) -> bool:
        entry = self._entries.get(key)
        if entry is None:
            return False
        freed = entry.finish_dma()
        if freed:
            self._entries.pop(key, None)
        return freed

    def conclude(self, key: Any, caller_id: int) -> bool:
        entry = self._entries.get(key)
        return False if entry is None else entry.conclude(caller_id)

    def release(self, key: Any, caller_id: int) -> bool:
        entry = self._entries.get(key)
        if entry is None:
            return False
        freed = entry.release(caller_id)
        if freed:
            self._entries.pop(key, None)
        return freed

    def expire_sweep(self, now_ms: int) -> list[Any]:
        freed_keys: list[Any] = []
        for key in list(self._entries.keys()):
            entry = self._entries[key]
            if entry.expire(now_ms):
                self._entries.pop(key, None)
                freed_keys.append(key)
        return freed_keys

    def get(self, key: Any) -> VerifiedLeaseEntry | None:
        return self._entries.get(key)

    def __len__(self) -> int:
        return len(self._entries)


__all__ = [
    "BACKEND",
    "BankerDecision",
    "BreakerPhase",
    "DecisionBlackBox",
    "ElasticAction",
    "LeasePhase",
    "ResumeAction",
    "TraceCertifier",
    "VerifiedBankerGate",
    "VerifiedCircuitBreaker",
    "VerifiedElasticController",
    "VerifiedLeaseEntry",
    "VerifiedLeaseTable",
    "VerifiedRecoveryLatch",
    "_native",
    "banker_decide",
    "boundary_allow_hop",
]
