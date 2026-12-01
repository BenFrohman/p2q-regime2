# p2q-regime2-private (PRIVATE)

Lean 4 / Mathlib formalization of `Conjecture3.Regime2.regime2_narrow_hensel_strip_empty`
(Benjamin Stanley Frohman's statement, verbatim):

```lean
theorem regime2_narrow_hensel_strip_empty (p r : ℤ)
    (hp : Nat.Prime p.toNat) (hr : Nat.Prime r.toNat)
    (h_lower : p < r) (h_strip : (r - p) ^ 2 < 15 * p)
    (h_div : r ^ 2 ∣ L p) : False
```

with `L p = p^3 - p^2 - 12`.

- `Regime2/Basic.lean`: definitions `L`, `Q`, `Delta`, `Delta9`; Runge squeeze for `d ≥ 4493`.
- `Regime2/Checker.lean`: Boolean checker for `1 ≤ d ≤ 4492`, `1 ≤ m ≤ 44`, and its soundness proof.
- `Regime2/Certs*.lean`: certificates `checkRange m lo n = true` proved by `decide +kernel`.
- `Regime2/Main.lean`: the main theorem.
- `Axioms.lean`: `#print axioms` for the main theorem (built in CI).
- `gen_lean.py`: regenerates all Lean sources. `sim.py`: Python cross-check (evidence only).

Built only by GitHub Actions (`.github/workflows/ci.yml`); the artifact `regime2-ci` holds the
build log, axioms output, scan result and manifest.
