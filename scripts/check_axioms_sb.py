#!/usr/bin/env python3
"""Fail unless exactly N `depends on axioms` lines (or 'does not depend') appear and each uses only standard axioms."""
import re, sys
text = open(sys.argv[1], encoding='utf-8').read()
want = int(sys.argv[2])
std = {'propext', 'Classical.choice', 'Quot.sound'}
found = 0
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
    found += 1
    axs = {a.strip() for a in (m.group(3) or '').split(',') if a.strip()}
    if not axs <= std:
        print('NONSTANDARD AXIOMS:', m.group(1), sorted(axs - std)); sys.exit(1)
    print('ok', m.group(1), sorted(axs))
if found != want:
    print(f'expected {want} axiom reports, found {found}'); sys.exit(1)
print(f'RESULT: {found} theorems, standard axioms only')
