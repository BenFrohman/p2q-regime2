#!/usr/bin/env python3
"""Check every `#print axioms` result reports no axioms at all."""
import re, sys
ALLOWED = set()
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
print("RESULT: every result does not depend on any axioms")
