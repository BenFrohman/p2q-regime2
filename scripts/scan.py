#!/usr/bin/env python3
"""Forbidden-token scan over EVERY tracked .lean file and the FULL build log (no skip lists)."""
import re, subprocess, sys
pat = re.compile(r'\bsorry\b|\badmit\b|native_decide|\bnative_decide\b|^\s*(private\s+|noncomputable\s+)*axiom\b|ofReduceBool', re.M)
files = subprocess.run(['git', 'ls-files', '*.lean'], capture_output=True, text=True, check=True).stdout.split()
bad = []
for f in files:
    for i, line in enumerate(open(f, encoding='utf-8').read().splitlines(), 1):
        if pat.search(line):
            bad.append(f'{f}:{i}: {line.strip()}')
log = sys.argv[1]
for i, line in enumerate(open(log, encoding='utf-8', errors='replace').read().splitlines(), 1):
    if pat.search(line) or "declaration uses 'sorry'" in line:
        bad.append(f'{log}:{i}: {line.strip()}')
print(f'scanned {len(files)} .lean files + {log}')
for f in files:
    print('  file:', f)
if bad:
    print('FORBIDDEN TOKENS FOUND:')
    print('\n'.join(bad))
    sys.exit(1)
print('RESULT: 0 occurrences of sorry / admit / native_decide / axiom / ofReduceBool')
