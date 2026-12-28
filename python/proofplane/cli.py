"""ProofPlane CLI (`proofplane trophy | certify | info`)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import proofplane

TROPHY_SUMMARY = [
    ("vLLM", 6, "Python/C++", ["#76155", "#76156", "#76157", "#76158", "#76277 (PR #76278)", "#76285 (PR #76287)"]),
    ("vLLM-Ascend", 2, "Python", ["#27432", "#27550 (PR #27551)"]),
    ("LMCache", 5, "Python/C++", ["#7674", "#7675", "#7676", "#7677", "#7686 (PR #7687)"]),
    ("SGLang", 7, "Python/Rust", ["#60083", "#60084", "#60085", "#60086", "#60207 (PR #60208)", "#60209 (PR #60210)", "#60415 (PR #60416)"]),
    ("NVIDIA Dynamo", 6, "Rust/Python", ["#21305", "#21306", "#21307", "#21308 (PR #21329)", "#21330 (PR #21332)", "#21331 (PR #21333)"]),
    ("TensorRT-LLM*", 5, "Python/C++", ["#24487 (PR #24488)", "#24489 (PR #24490)", "#24491 (PR #24492)", "#24493 (PR #24494)", "#24495 (PR #24496)"]),
    ("Mooncake*", 4, "C++", ["#6768 (PR #6769)", "#6770 (PR #6771)", "#6772 (PR #6773)", "#6774 (PR #6775)"]),
    ("llm-d*", 5, "Go", ["#5775 (PR #5776)", "#5777 (PR #5778)", "#5779 (PR #5780)", "#5781 (PR #5782)", "#5787 (PR #5788)"]),
]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofplane",
        description="ProofPlane v5.1 — Six Universal Laws of Distributed Serving (Lean 4 -> 2.5-61ns Native Shields)",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("info", help="Show version, native backend, and Six Universal Laws")
    sub.add_parser("trophy", help="Show empirically validated Trophy Wall (40 bugs across 8 engines)")
    cert = sub.add_parser("certify", help="Certify a JSONL decision trace against Lean 4 native kernel")
    cert.add_argument("trace_path", type=Path)

    args = parser.parse_args(argv)
    if args.cmd == "info":
        print(f"ProofPlane v{proofplane.__version__} (backend={proofplane.BACKEND})")
        print("Six Universal Laws: A1 AffineResource | A2 EpochSeparation | A3 BoundedLiveness")
        print("                    A4 CommitBeforeRelease | A5 LyapunovHysteresis | A6 TotalBoundary")
        return 0
    if args.cmd == "trophy":
        total = sum(n for _, n, _, _ in TROPHY_SUMMARY)
        print(f"=== ProofPlane Cross-Engine Trophy Wall ({total} verified bugs across 8 serving engines, 4 languages) ===")
        for repo, count, lang, items in TROPHY_SUMMARY:
            print(f"  {repo:15s} [{lang:11s}] ({count}): {', '.join(items)}")
        print("  (* = Wave-3 zero-shot out-of-sample generalization repos audited after freezing Laws A1..A6)")
        return 0
    if args.cmd == "certify":
        report = proofplane.TraceCertifier.certify_jsonl(args.trace_path)
        print(json.dumps(report, indent=2))
        return 0 if report["mismatches"] == 0 else 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
