#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Check every `#print axioms` result uses only propext, Classical.choice, Quot.sound (or none)."""
import re, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1], encoding="utf-8").read()
expected = int(sys.argv[2])
results = re.findall(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
bad = []
for name, msg, axs in results:
    used = {a.strip() for a in axs.split(",") if a.strip()}
    if not used <= ALLOWED:
        bad.append(f"{name}: {sorted(used - ALLOWED)}")
print(f"{len(results)} #print axioms results (expected {expected})")
if bad or len(results) != expected or "error" in text:
    print("FAIL"); print("\n".join(bad)); sys.exit(1)
print("RESULT: every result uses only propext, Classical.choice, Quot.sound (or no axioms)")
