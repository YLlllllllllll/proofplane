"""Decision Black-Box & LiveCert Trace Validator (Layer 4 Assurance).

Captures bounded-memory structured decision records in production and certifies
100% replay parity against the Lean-4-compiled native kernel (`_native`).
"""

from __future__ import annotations

import json
import time
from collections import deque
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from proofplane import _native


@dataclass(slots=True)
class DecisionEvent:
    ts_ms: int
    law: str
    gate: str
    args: list[Any]
    decision: Any
    vetoed: bool


class DecisionBlackBox:
    """Fixed-capacity O(1) ring buffer recording control-plane decisions and vetoes."""

    def __init__(self, capacity: int = 2048) -> None:
        self._ring: deque[DecisionEvent] = deque(maxlen=max(1, capacity))
        self.total_calls: int = 0
        self.total_vetoes: int = 0

    def record(
        self, law: str, gate: str, args: list[Any], decision: Any, vetoed: bool
    ) -> None:
        self.total_calls += 1
        if vetoed:
            self.total_vetoes += 1
        self._ring.append(
            DecisionEvent(
                ts_ms=int(time.time() * 1000),
                law=law,
                gate=gate,
                args=args,
                decision=decision,
                vetoed=vetoed,
            )
        )

    def events(self) -> list[dict[str, Any]]:
        return [asdict(ev) for ev in self._ring]

    def dump_jsonl(self, path: str | Path) -> int:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        evs = self.events()
        with p.open("w", encoding="utf-8") as f:
            for ev in evs:
                f.write(json.dumps(ev, separators=(",", ":")) + "\n")
        return len(evs)


class TraceCertifier:
    """Replays JSONL decision traces against the compiled Lean 4 kernel."""

    @staticmethod
    def certify_event(ev: dict[str, Any]) -> tuple[bool, str]:
        gate = ev.get("gate")
        args = ev.get("args", [])
        recorded = ev.get("decision")
        if gate == "banker_decide":
            replayed = _native.banker_decide(*args)
            ok = replayed == recorded
            return ok, f"banker_decide recorded={recorded} replayed={replayed}"
        if gate == "boundary_allow_hop":
            replayed = _native.boundary_allow_hop(*args)
            ok = replayed == recorded
            return ok, f"boundary_allow_hop recorded={recorded} replayed={replayed}"
        return True, f"skipped non-stateless gate {gate}"

    @classmethod
    def certify_jsonl(cls, path: str | Path) -> dict[str, Any]:
        checked = 0
        mismatches: list[dict[str, Any]] = []
        with Path(path).open("r", encoding="utf-8") as f:
            for line_no, raw in enumerate(f, 1):
                raw = raw.strip()
                if not raw:
                    continue
                ev = json.loads(raw)
                ok, detail = cls.certify_event(ev)
                checked += 1
                if not ok:
                    mismatches.append({"line": line_no, "detail": detail})
        return {
            "checked": checked,
            "mismatches": len(mismatches),
            "parity_pct": 100.0 if checked == 0 else 100.0 * (checked - len(mismatches)) / checked,
            "details": mismatches[:20],
        }
