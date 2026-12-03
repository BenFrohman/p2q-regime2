/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import ResidualArith.HenselNarrow

/-!
# ResidualArith.R2Bound: the exact R2 identity and the bound `r² < p³`

This module records what the linear elimination actually gives for an R2 form
`N = r³ s`. It is a **bound**, not a closure of residual R2.

* `r2_exact_identity`: substituting `N = r³ s` and `P = r²(r-1)(s-1)` into
  `(p-1)N - p P` yields `r² (p(r-1) + (p-r)s)`.
* `elim_phi_L`: the same left-hand side, written at `N = p²q + 12` and
  `P = p(p-1)(q-1)+12`, equals `L(p) = p³ - p² - 12` (the existing `L`).
* `r2_dvd_L`: those two substitutions together give the exact divisibility
  `r² ∣ L(p)`.
* `r2_sq_lt_cube`: if `p ≥ 5`, `r ≠ 0` and `r² k = L(p)`, then `r² < p³`.
  The hypothesis `k ≥ 1` is not assumed; it is derived from `L(p) > 0`
  (`r2_k_ge_one`).

For a positive prime `r` this is the integer form of `r < p^{3/2}`. The residual
ledger already places R2 inside `p < r < p^{3/2}`. The open “wide R2” line of
that ledger is the part of the strip **outside** the narrow Hensel window
`(r-p)² < 15p`, not the region `r ≥ p^{3/2}`. This file does not close that
open case, does not close the narrow strip, and does not change the ledger.

The second (σ) elimination constant, if referred to, is
`p⁴ + p³ + p² - 12p - 12` (not `13p²`); it is not used in the proofs below.

Pure arithmetic. Residual R2 remains open.
-/

namespace ResidualArith

/-- `0 < L(p)` for every integer `p ≥ 5`. -/
theorem L_pos (p : ℤ) (hp : p ≥ 5) : 0 < L p := by
  have hp0 : (0 : ℤ) ≤ p := by omega
  have hsq : 25 ≤ p ^ 2 := by
    have : (5 : ℤ) * 5 ≤ p * p := mul_le_mul hp hp (by omega) hp0
    simpa [pow_two] using this
  have hfac : 100 ≤ p ^ 2 * (p - 1) := by
    have : (25 : ℤ) * 4 ≤ p ^ 2 * (p - 1) :=
      mul_le_mul hsq (by omega) (by omega) (sq_nonneg p)
    norm_num at this
    exact this
  unfold L
  have : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by ring
  linarith

/-- `L(p) < p³` for every integer `p` (in particular for `p ≥ 5`). -/
theorem L_lt_cube (p : ℤ) : L p < p ^ 3 := by
  unfold L
  linarith [sq_nonneg p]

/-- Exact R2 identity: for `N = r³ s` and `P = r²(r-1)(s-1)`,
`(p-1)N - p P = r² (p(r-1) + (p-r)s)`. -/
theorem r2_exact_identity (p r s : ℤ) :
    (p - 1) * (r ^ 3 * s) - p * (r ^ 2 * (r - 1) * (s - 1)) =
      r ^ 2 * (p * (r - 1) + (p - r) * s) := by
  ring

/-- Linear elimination at `N = p²q + 12`, `P = p(p-1)(q-1)+12`:
the left-hand side equals `L(p)`. -/
theorem elim_phi_L (p q : ℤ) :
    (p - 1) * (p ^ 2 * q + 12) - p * (p * (p - 1) * (q - 1) + 12) = L p := by
  unfold L
  ring

/-- If `N = p²q + 12 = r³ s` and `P = p(p-1)(q-1)+12 = r²(r-1)(s-1)`, then
`r² ∣ L(p)`. Primality of `r` or `s` is not used. -/
theorem r2_dvd_L (p q r s : ℤ)
    (hN : p ^ 2 * q + 12 = r ^ 3 * s)
    (hP : p * (p - 1) * (q - 1) + 12 = r ^ 2 * (r - 1) * (s - 1)) :
    r ^ 2 ∣ L p := by
  have h := elim_phi_L p q
  rw [hN, hP, r2_exact_identity] at h
  exact ⟨p * (r - 1) + (p - r) * s, h.symm⟩

/-- From `r² k = L(p)` with `p ≥ 5` and `r ≠ 0`, conclude `k ≥ 1`.
This uses `L(p) > 0`; `k ≥ 1` is not an extra assumption. -/
theorem r2_k_ge_one (p r k : ℤ) (hp : p ≥ 5) (hr : r ≠ 0) (heq : r ^ 2 * k = L p) :
    1 ≤ k := by
  have hLpos := L_pos p hp
  have hr2pos : (0 : ℤ) < r ^ 2 := by
    rcases lt_trichotomy r 0 with h | h | h
    · nlinarith
    · exact (hr h).elim
    · nlinarith
  have hprod : 0 < r ^ 2 * k := by
    rw [heq]
    exact hLpos
  have hkpos : 0 < k := by
    by_contra hk
    have : r ^ 2 * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr2pos) (by omega)
    linarith
  omega

/-- If `p ≥ 5`, `r ≠ 0` and `r² k = L(p)`, then `r² < p³`.

This is a bound, not a closure: it is the integer form of `|r| < p^{3/2}`.
The residual ledger already uses `r < p^{3/2}` to place R2 in the strip
`p < r < p^{3/2}`. Wide R2 (the part of that strip outside the narrow window
`(r-p)² < 15p`) remains open. -/
theorem r2_sq_lt_cube (p r k : ℤ)
    (hp : p ≥ 5) (hr : r ≠ 0) (heq : r ^ 2 * k = L p) :
    r ^ 2 < p ^ 3 := by
  have hLlt := L_lt_cube p
  have hr2pos : (0 : ℤ) < r ^ 2 := by
    rcases lt_trichotomy r 0 with h | h | h
    · nlinarith
    · exact (hr h).elim
    · nlinarith
  have hk := r2_k_ge_one p r k hp hr heq
  have hle : r ^ 2 ≤ r ^ 2 * k := by
    have : r ^ 2 * 1 ≤ r ^ 2 * k := mul_le_mul_of_nonneg_left hk (le_of_lt hr2pos)
    simpa using this
  calc
    r ^ 2 ≤ r ^ 2 * k := hle
    _ = L p := heq
    _ < p ^ 3 := hLlt

end ResidualArith
