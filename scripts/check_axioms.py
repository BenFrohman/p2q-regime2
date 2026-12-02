#!/usr/bin/env python3
"""Check every `#print axioms` result in the given file uses only the standard axioms."""
import re, sys
STD = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1], encoding="utf-8").read()
expected = int(sys.argv[2])
results = re.findall(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
bad = []
for name, msg, axs in results:
    used = {a.strip() for a in axs.split(",") if a.strip()}
    if not used <= STD:
        bad.append(f"{name}: {sorted(used - STD)}")
print(f"{len(results)} #print axioms results (expected {expected})")
if bad or len(results) != expected or "error" in text:
    print("FAIL"); print("\n".join(bad)); sys.exit(1)
print("RESULT: all results use only propext / Classical.choice / Quot.sound")
