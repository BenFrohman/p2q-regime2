#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Verify the PhiSigmaBox Truth Gate (semantics lock)."""
import hashlib
import json
import os
import re
import sys

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\bsorry\b|\badmit\b|native_decide|^\s*(private\s+|noncomputable\s+|unsafe\s+)*axiom\b|ofReduceBool|sorryAx",
    re.M,
)

def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()

def sha256_file(path: str) -> str:
    with open(path, "rb") as f:
        return sha256_bytes(f.read())

def extract_decl(text: str, kind: str, name: str) -> str:
    m = re.search(rf"^{kind}\s+{re.escape(name)}\b.*?(?=\n(?:/--|--|def\s|theorem\s|private\s|end\s)|\Z)", text, re.M | re.S)
    if not m:
        raise ValueError(f"Could not locate {kind} {name} in PhiSigmaBox/Semantics.lean")
    return m.group(0).strip()

def check_static():
    errs = []
    for req in ("PhiSigmaBox/Semantics.lean", "truth-gate.lock.json", "TRUTH_GATE.md", "lean-toolchain"):
        if not os.path.isfile(req):
            errs.append(f"Missing required file: {req}")
    if errs:
        print("FAIL"); print("\n".join(errs)); sys.exit(1)

    sem = open("PhiSigmaBox/Semantics.lean", encoding="utf-8").read()
    lock = json.load(open("truth-gate.lock.json", encoding="utf-8"))
    tc = open("lean-toolchain", encoding="utf-8").read().strip()

    if lock.get("toolchain") != tc:
        errs.append(f"toolchain mismatch: lock={lock.get('toolchain')!r} != {tc!r}")

    paper_path = lock["paper"]["path"]
    if not os.path.isfile(paper_path):
        errs.append(f"Missing paper file: {paper_path}")
    else:
        got_paper_sha = sha256_file(paper_path)
        if got_paper_sha != lock["paper"]["sha256"]:
            errs.append(f"paper sha256 mismatch: {got_paper_sha} != {lock['paper']['sha256']}")
        if lock["paper"]["sha256"] not in sem:
            errs.append("PhiSigmaBox/Semantics.lean does not record the paper SHA-256")

    if "Verbatim English quote:" not in sem:
        errs.append("PhiSigmaBox/Semantics.lean missing verbatim English quote")

    if FORBIDDEN.search(sem):
        errs.append("PhiSigmaBox/Semantics.lean contains a forbidden token")

    decls = {
        "formalClaimSha256": extract_decl(sem, "def", "formal_claim"),
        "paperClaimSha256": extract_decl(sem, "def", "paper_claim"),
        "correspondenceSha256": extract_decl(sem, "theorem", "intended_correspondence"),
        "publicTheoremSha256": extract_decl(sem, "theorem", "paper_claim_holds"),
    }

    # Anti-vacuity checks
    if re.search(r"\b(formal_claim|BoxEmpty|Jumps|sigmaForm|phiForm)\b", decls["paperClaimSha256"]):
        errs.append("paper_claim references formal_claim or internal PhiSigmaBox definitions")
    if re.search(r":=\s*(Iff\.rfl|rfl)\b|by\s+(exact\s+)?(Iff\.rfl|rfl)\b", decls["correspondenceSha256"]):
        errs.append("intended_correspondence is proved trivially by Iff.rfl / rfl")
    if "intended_correspondence.mp" not in decls["publicTheoremSha256"]:
        errs.append("paper_claim_holds is not derived via intended_correspondence.mp")

    if "--print-hashes" in sys.argv:
        out = {k: sha256_bytes(v.encode("utf-8")) for k, v in decls.items()}
        out["paperSha256"] = sha256_file(paper_path)
        print(json.dumps(out, indent=2))
        sys.exit(0)

    for k, src in decls.items():
        got = sha256_bytes(src.encode("utf-8"))
        exp = lock["declarations"].get(k)
        if got != exp:
            errs.append(f"{k} mismatch: got {got}, expected {exp}")

    if not lock.get("approver"):
        errs.append("truth-gate.lock.json missing approver")

    if errs:
        print("FAIL"); print("\n".join(errs)); sys.exit(1)
    print("STATIC TRUTH GATE CHECK: PASS")

def check_axioms(log_path: str):
    txt = open(log_path, encoding="utf-8", errors="replace").read()
    results = re.findall(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", txt)
    errs = []
    if len(results) < 49:
        errs.append(f"Expected at least 49 axiom lines, got {len(results)}")
    for name, _, axs in results:
        used = {a.strip() for a in axs.split(",") if a.strip()}
        if not used <= STD_AXIOMS:
            errs.append(f"Non-standard axioms on {name}: {sorted(used - STD_AXIOMS)}")
    if "error" in txt.lower() or FORBIDDEN.search(txt):
        errs.append("Axiom log contains error or forbidden token")
    if errs:
        print("FAIL"); print("\n".join(errs)); sys.exit(1)
    print(f"AXIOM TRUTH GATE CHECK: PASS ({len(results)} declarations, standard axioms only)")

if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--axiom-log":
        check_axioms(sys.argv[2])
    else:
        check_static()
