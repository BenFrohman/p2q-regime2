#!/usr/bin/env bash
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/verify_truth_gate.py
lake build PhiSigmaBox.Semantics
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean PhiSigmaBoxAxioms.lean > "$log" 2>&1
python3 scripts/verify_truth_gate.py --axiom-log "$log"
