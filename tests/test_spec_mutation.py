"""IronSpec++ Spec Mutation Testing Suite for ProofPlane v5.1 (30 Mutants, Laws A1..A6).

Injects 30 realistic semantic control-plane bugs (mutants) directly into copies
of the Lean 4 automata, adversarial network, and C-ABI modules, and verifies
that Lean 4's kernel REJECTS 100% of mutants (proving non-vacuity and complete
specification sensitivity across all 6 Universal Laws).
"""

from __future__ import annotations

import json
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"


@dataclass(frozen=True)
class Mutant:
    id: str
    law: str
    rel_path: str
    target: str
    replacement: str
    desc: str


MUTANTS: list[Mutant] = [
    # --- CircuitBreaker (Laws A2, A3, A6) ---
    Mutant(
        "M01", "A2", "ProofPlane/Automata/CircuitBreaker.lean",
        "    | .open_ => s",
        "    | .open_ => { s with phase := .closed }",
        "Allow recordSuccess to close OPEN breaker (vLLM #76277 / SGLang #60209)",
    ),
    Mutant(
        "M02", "A2", "ProofPlane/Automata/CircuitBreaker.lean",
        "  if msgEpoch < s.epoch then s",
        "  if false then s",
        "Drop stale-epoch check in recordSuccess",
    ),
    Mutant(
        "M03", "A6", "ProofPlane/Automata/CircuitBreaker.lean",
        "  if !isFault || msgEpoch < s.epoch then s",
        "  if msgEpoch < s.epoch then s",
        "Let non-fault 4xx errors trip CircuitBreaker (Dynamo #21330)",
    ),
    Mutant(
        "M04", "A3", "ProofPlane/Automata/CircuitBreaker.lean",
        "    if s.probeInFlight then\n      (false, s, s.epoch)",
        "    if s.probeInFlight then\n      (true, s, s.epoch)",
        "Allow concurrent half-open probe stampede (LMCache #7686)",
    ),
    Mutant(
        "M13", "A2", "ProofPlane/Automata/CircuitBreaker.lean",
        "  if !isFault || msgEpoch < s.epoch then s",
        "  if !isFault then s",
        "Drop stale-epoch fence in recordFailure",
    ),
    Mutant(
        "M14", "A3", "ProofPlane/Automata/CircuitBreaker.lean",
        "    if nowMs < s.openUntilMs then\n      (false, s, s.epoch)",
        "    if true then\n      (false, s, s.epoch)",
        "Disable cooldown recovery causing permanent breaker lockout (LMCache #7686)",
    ),
    Mutant(
        "M15", "A3", "ProofPlane/Automata/CircuitBreaker.lean",
        "      { phase := .closed\n        failures := 0\n        epoch := s.epoch + 1",
        "      { phase := .closed\n        failures := s.failures\n        epoch := s.epoch + 1",
        "Forget to reset failure streak on half-open recovery",
    ),
    # --- LeaseTable (Laws A1, A3, A4, A6) ---
    Mutant(
        "M05", "A1", "ProofPlane/Automata/LeaseTable.lean",
        "  else if caller != e.ownerId then\n    (false, e)\n  else if e.inFlightDma > 0 then\n    (false, { e with phase := .draining })",
        "  else if caller != e.ownerId then\n    (false, e)\n  else if e.inFlightDma > 0 then\n    (true, emptyEntry)",
        "Free buffer on release while DMA is in-flight (LMCache #7674 WAF)",
    ),
    Mutant(
        "M06", "A1", "ProofPlane/Automata/LeaseTable.lean",
        "  else if caller != e.ownerId then\n    (false, e)",
        "  else if false then\n    (false, e)",
        "Allow non-owner to release another owner's lease (SGLang #60207)",
    ),
    Mutant(
        "M16", "A1", "ProofPlane/Automata/LeaseTable.lean",
        "  if e.phase == .active && caller == e.ownerId then\n    (true, { e with inFlightDma := e.inFlightDma + 1 })",
        "  if e.phase == .active then\n    (true, { e with inFlightDma := e.inFlightDma + 1 })",
        "Allow non-owner to start DMA on active lease",
    ),
    Mutant(
        "M17", "A1", "ProofPlane/Automata/LeaseTable.lean",
        "  if e.phase == .free || e.ttlMs == 0 || nowMs < e.createdMs + e.ttlMs then\n    (false, e)\n  else if e.inFlightDma > 0 then\n    (false, { e with phase := .draining })",
        "  if e.phase == .free || e.ttlMs == 0 || nowMs < e.createdMs + e.ttlMs then\n    (false, e)\n  else if e.inFlightDma > 0 then\n    (true, emptyEntry)",
        "Allow TTL sweep to physically free buffer during active RDMA write",
    ),
    Mutant(
        "M18", "A3", "ProofPlane/Automata/LeaseTable.lean",
        "  if e.phase == .free || e.ttlMs == 0 || nowMs < e.createdMs + e.ttlMs then",
        "  if true then",
        "Disable TTL orphan reclamation (vLLM #76158 permanent leak)",
    ),
    Mutant(
        "M19", "A1", "ProofPlane/Automata/LeaseTable.lean",
        "  | .concluded =>\n    (false, false, e)",
        "  | .concluded =>\n    (true, false, { e with ownerId := reqOwner })",
        "Clobber concluded transfer record on duplicate room arrival",
    ),
    # --- Adversarial Network (Laws A2, A6) ---
    Mutant(
        "M07", "A6", "ProofPlane/Network.lean",
        "    | .failClosed => .failed",
        "    | .failClosed => st",
        "Keep colliding in-flight room alive under failClosed (cross-tenant KV leak)",
    ),
    Mutant(
        "M28", "A2", "ProofPlane/Network.lean",
        "  if m.msgEpoch < s.curEpoch then s",
        "  if false then s",
        "Drop restart incarnation epoch guard allowing old failure to poison fresh worker",
    ),
    # --- BankerGate (Laws A1, A3, A6) ---
    Mutant(
        "M08", "A3", "ProofPlane/Automata/BankerGate.lean",
        "  else if inp.usedKv == 0 && inp.pendingKv == 0 && inp.inflight == 0 then\n    .admitEmptyBypass",
        "  else if false then\n    .admitEmptyBypass",
        "Remove emptyBypass causing empty-cluster deadlock (Dynamo DYN-V43-2)",
    ),
    Mutant(
        "M20", "A6", "ProofPlane/Automata/BankerGate.lean",
        "  if !inp.scrapeOk || inp.safeCap == 0 || inp.maxSlots == 0 then\n    .denyScrape",
        "  if !inp.scrapeOk || inp.safeCap == 0 || inp.maxSlots == 0 then\n    .admitNormal",
        "Fail OPEN on scrape failure / zero capacity",
    ),
    Mutant(
        "M21", "A1", "ProofPlane/Automata/BankerGate.lean",
        "  else if inp.usedKv + inp.pendingKv + inp.needKv ≤ inp.safeCap then",
        "  else if inp.usedKv + inp.needKv ≤ inp.safeCap then",
        "Omit pendingKv in admission conservation check causing KV OOM",
    ),
    Mutant(
        "M22", "A1", "ProofPlane/Automata/BankerGate.lean",
        "  else if inp.inflight ≥ inp.maxSlots then",
        "  else if inp.inflight > inp.maxSlots then",
        "Off-by-one slot boundary allowing inflight == maxSlots admission",
    ),
    # --- ElasticController (Laws A1, A4, A5) ---
    Mutant(
        "M09", "A5", "ProofPlane/Automata/ElasticController.lean",
        "  else if t.nowMs ≥ s.cooldownUntilMs && s.draining == 0 && s.nDecode > p.dFloor &&",
        "  else if t.nowMs ≥ s.cooldownUntilMs && s.draining == 0 && s.nDecode ≥ p.dFloor &&",
        "Weaken D-floor check from > to >= allowing breach below dFloor",
    ),
    Mutant(
        "M23", "A5", "ProofPlane/Automata/ElasticController.lean",
        "  if t.dKvMilli ≥ p.reclaimKvMinMilli && s.nPrefill > p.pFloor then",
        "  if t.dKvMilli ≥ p.reclaimKvMinMilli && s.nPrefill ≥ p.pFloor then",
        "Weaken P-floor check from > to >= allowing breach below pFloor",
    ),
    Mutant(
        "M24", "A4", "ProofPlane/Automata/ElasticController.lean",
        "s.draining == 0 && s.nDecode > p.dFloor",
        "true && s.nDecode > p.dFloor",
        "Bypass drain-before-switch gate during active worker drain",
    ),
    Mutant(
        "M25", "A1", "ProofPlane/Automata/ElasticController.lean",
        "        nPrefill := s.nPrefill - 1\n        nDecode := s.nDecode + 1",
        "        nPrefill := s.nPrefill - 1\n        nDecode := s.nDecode",
        "Drop worker during reclaimD violating accelerator conservation",
    ),
    # --- RecoveryLatch (Laws A2, A4) ---
    Mutant(
        "M10", "A4", "ProofPlane/Automata/RecoveryLatch.lean",
        "  if s.phase == .serving && !s.endpointUnregistered && !s.rejectNew then",
        "  if s.phase == .serving then",
        "Ignore endpointUnregistered on resume early-return (Dynamo #21331)",
    ),
    Mutant(
        "M26", "A2", "ProofPlane/Automata/RecoveryLatch.lean",
        "  if attemptGen < s.generation then s\n  else if s.phase == .resuming then",
        "  if false then s\n  else if s.phase == .resuming then",
        "Drop stale generation fence in commitRegistered",
    ),
    Mutant(
        "M27", "A4", "ProofPlane/Automata/RecoveryLatch.lean",
        "  else { s with phase := .resuming }",
        "  else { s with phase := .resuming, endpointUnregistered := false }",
        "Clear endpointUnregistered on failed register causing zombie worker",
    ),
    # --- Compiled C-ABI ExportABI (Laws A1, A2, A5, A6) ---
    Mutant(
        "M11", "A6", "ProofPlane/ExportABI.lean",
        "  if rawSigned ≥ 0x80000000 then 0",
        "  if false then 0",
        "Drop negative-hop fail-closed check in C-ABI (GLUE-2)",
    ),
    Mutant(
        "M12", "A1", "ProofPlane/ExportABI.lean",
        "  else if usedKv ≤ safeCap && pendingKv ≤ (safeCap - usedKv) &&\n          needKv ≤ (safeCap - usedKv - pendingKv) then",
        "  else if usedKv + pendingKv + needKv ≤ safeCap then",
        "Replace overflow-free UInt64 check with wrapping addition in ExportABI",
    ),
    Mutant(
        "M29", "A5", "ProofPlane/ExportABI.lean",
        "  if expandMaxMilli ≥ reclaimMinMilli then\n    packElastic 0 0 nP nD",
        "  if false then\n    packElastic 0 0 nP nD",
        "Drop invalid-deadband fail-closed guard in compiled C-ABI",
    ),
    Mutant(
        "M30", "A2", "ProofPlane/ExportABI.lean",
        "  else if phase == 1 then\n    packCb 0 1 0 0 failures epoch",
        "  else if phase == 1 then\n    packCb 1 0 0 0 0 (epoch + 1)",
        "Allow C-ABI pp_cb_record_success to close OPEN breaker directly",
    ),
]


def _check_one(args: tuple[Mutant, Path, dict[str, str]]) -> tuple[str, str, str, bool]:
    m, td, env = args
    src_path = LEAN_DIR / m.rel_path
    orig = src_path.read_text(encoding="utf-8")
    assert m.target in orig, f"Mutant {m.id} target not found in {m.rel_path}"
    mutated = orig.replace(m.target, m.replacement, 1)
    out_file = td / f"{m.id}_{Path(m.rel_path).name}"
    out_file.write_text(mutated, encoding="utf-8")
    proc = subprocess.run(
        ["lean", str(out_file)],
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        timeout=45,
    )
    return (m.id, m.law, m.desc, proc.returncode != 0)


def run_mutation_suite() -> tuple[int, int, list[tuple[str, str, str, bool]]]:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan/bin'}:{env.get('PATH', '')}"
    env["LEAN_PATH"] = str(LEAN_DIR / ".lake/build/lib/lean")

    with tempfile.TemporaryDirectory(prefix="pp_mut30_") as td_str:
        td = Path(td_str)
        with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 4)) as pool:
            results = list(pool.map(_check_one, [(m, td, env) for m in MUTANTS]))
    killed = sum(1 for r in results if r[3])
    return killed, len(MUTANTS), results


def test_ironspec_mutation_100_percent() -> None:
    killed, total, results = run_mutation_suite()
    survived = [r for r in results if not r[3]]
    assert killed == total, f"Mutants survived: {survived}"


if __name__ == "__main__":
    killed, total, results = run_mutation_suite()
    pct = 100.0 * killed / total
    by_law: dict[str, dict[str, int]] = {}
    for mid, law, _desc, ok in results:
        slot = by_law.setdefault(law, {"killed": 0, "total": 0})
        slot["total"] += 1
        if ok:
            slot["killed"] += 1
    out = {
        "killed": killed,
        "total": total,
        "kill_rate_pct": round(pct, 1),
        "by_law": by_law,
        "mutants": [{"id": mid, "law": law, "desc": desc, "killed": ok} for mid, law, desc, ok in results],
    }
    (ROOT / "build" / "mutation_results.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"=== IronSpec++ 30-Mutant Suite: {killed}/{total} ({pct:.1f}%) KILLED ===")
    for mid, law, desc, ok in results:
        status = "KILLED" if ok else "SURVIVED"
        print(f"  [{mid}] Law {law}: {status:8s} — {desc}")
    raise SystemExit(0 if killed == total else 1)
