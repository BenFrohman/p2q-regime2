/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import ResidualArith.HenselNarrow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# ResidualArith.R2Bound: divisibility closes `r ≥ p^{3/2}`

This module kernel-checks Ben's divisibility bound for an R2 form `N = r³ s`.

* `L_pos_iff`: for `p : ℤ`, `0 < L(p)` if and only if `3 ≤ p`. In particular
  `L(p) > 0` for every natural number `p ≥ 3` (and not for `p = 0, 1, 2`).
* `L_lt_cube`: `L(p) < p³` for every integer `p`.
* `r2_exact_identity`: substituting `N = r³ s` and `P = r²(r-1)(s-1)` into
  `(p-1)N - p P` yields `r² (p(r-1) + (p-r)s)`.
* `elim_phi_L`: the same left-hand side at `N = p²q + 12` and
  `P = p(p-1)(q-1)+12` equals `L(p)`.
* `r2_dvd_L`: those two substitutions give `r² ∣ L(p)`.
* `r2_sq_le_L_lt_cube` (and the `ℕ` form `r2_sq_le_Lnat_lt_cube`): if
  `3 ≤ p` and `r² ∣ L(p)`, then `r² ≤ L(p) < p³`, hence `r² < p³`.
* `r2_closes_ge_three_halves` and `r2_closes_ge_three_halves_real`: under the
  same hypotheses, and `0 ≤ r` in the real form, one cannot have `p³ ≤ r²`,
  equivalently `p^{3/2} ≤ r`. This closes the region `r ≥ p^{3/2}`.
* `r2_form_sq_lt_cube`: the same bound in the R2 shape used by this repo
  (`N = r³ s = p²q + 12` and the totient jump for `P`).
* `L_seven` and `L_seven_lt_19_sq`: the sanity fact `L(7) = 282 < 19² = 361`.

The remaining open region of Hypothesis R2 is the strip `p < r < p^{3/2}`
with `r² ∣ L(p)`. That strip is treated separately in `R2StripCheck` for
primes `5 ≤ p ≤ 500`; it stays open for `p > 500`. This file does not close
the narrow Hensel window, box `(7,9)`, R3, or `ω(N) ≥ 4`.
-/

namespace ResidualArith

/-- `L(p)` as a natural number: `p³ - p² - 12`. This equals `L ↑p` once
`3 ≤ p`, which is the exact range where the right-hand side is positive, so
the `ℕ`-subtraction is faithful. -/
def Lnat (p : ℕ) : ℕ := p ^ 3 - p ^ 2 - 12

/-- `L(p) ≤ 0` for every integer `p ≤ 2`. -/
theorem L_nonpos_of_le_two (p : ℤ) (hp : p ≤ 2) : L p ≤ 0 := by
  unfold L
  have hshape : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by ring
  rcases le_or_gt p 1 with h | h
  · have : p ^ 2 * (p - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) (by omega)
    linarith
  · have hp2 : p = 2 := by omega
    subst hp2
    norm_num

/-- `0 < L(p)` for every integer `p ≥ 3`. -/
theorem L_pos_of_ge_three (p : ℤ) (hp : 3 ≤ p) : 0 < L p := by
  have hp0 : (0 : ℤ) ≤ p := by omega
  have hsq : (9 : ℤ) ≤ p ^ 2 := by
    have : (3 : ℤ) * 3 ≤ p * p := mul_le_mul hp hp (by omega) hp0
    simpa [pow_two] using this
  have hfac : (18 : ℤ) ≤ p ^ 2 * (p - 1) := by
    have : (9 : ℤ) * 2 ≤ p ^ 2 * (p - 1) :=
      mul_le_mul hsq (by omega) (by omega) (sq_nonneg p)
    simpa using this
  unfold L
  have : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by ring
  linarith

/-- Exact positivity range: `0 < L(p)` if and only if `3 ≤ p`. -/
theorem L_pos_iff (p : ℤ) : 0 < L p ↔ 3 ≤ p := by
  constructor
  · intro h
    by_contra hne
    have : p ≤ 2 := by omega
    have := L_nonpos_of_le_two p this
    linarith
  · exact L_pos_of_ge_three p

/-- `L(p) < p³` for every integer `p`. -/
theorem L_lt_cube (p : ℤ) : L p < p ^ 3 := by
  unfold L
  linarith [sq_nonneg p]

/-- On `3 ≤ p`, the natural-number form `Lnat p` matches `L ↑p`. -/
theorem Lnat_coe (p : ℕ) (hp : 3 ≤ p) : (Lnat p : ℤ) = L p := by
  unfold Lnat L
  have hLpos := L_pos_of_ge_three (p : ℤ) (by exact_mod_cast hp)
  have hle : (p : ℤ) ^ 2 + 12 < (p : ℤ) ^ 3 := by
    unfold L at hLpos
    linarith
  have hleN : p ^ 2 + 12 ≤ p ^ 3 := by
    have : (p ^ 2 + 12 : ℤ) ≤ (p : ℤ) ^ 3 := by linarith
    exact_mod_cast this
  have hpow : p ^ 2 ≤ p ^ 3 := le_trans (Nat.le_add_right _ 12) hleN
  have h12 : 12 ≤ p ^ 3 - p ^ 2 := Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hleN)
  rw [Nat.cast_sub h12, Nat.cast_sub hpow]
  simp

/-- `Lnat p` is positive for `p ≥ 3`. -/
theorem Lnat_pos (p : ℕ) (hp : 3 ≤ p) : 0 < Lnat p := by
  have := L_pos_of_ge_three (p : ℤ) (by exact_mod_cast hp)
  have hcoe := Lnat_coe p hp
  have : (0 : ℤ) < Lnat p := by simpa [hcoe]
  exact_mod_cast this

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

/-- If `3 ≤ p` and `r² ∣ L(p)`, then `r² ≤ L(p) < p³`, hence `r² < p³`. -/
theorem r2_sq_le_L_lt_cube {p r : ℤ} (hp : 3 ≤ p) (hdvd : r ^ 2 ∣ L p) :
    r ^ 2 ≤ L p ∧ L p < p ^ 3 ∧ r ^ 2 < p ^ 3 := by
  obtain ⟨k, hk⟩ := hdvd
  have hLpos := L_pos_of_ge_three p hp
  have hLlt := L_lt_cube p
  have hr2nonneg : (0 : ℤ) ≤ r ^ 2 := sq_nonneg r
  have hkpos : 0 < k := by
    have hprod : 0 < r ^ 2 * k := by
      rw [← hk]
      exact hLpos
    have hr2ne : r ^ 2 ≠ 0 := by
      intro h0
      have : L p = 0 := by rw [hk, h0, zero_mul]
      linarith
    have hr2pos : 0 < r ^ 2 := lt_of_le_of_ne hr2nonneg (Ne.symm hr2ne)
    nlinarith
  have hk1 : 1 ≤ k := by omega
  have hle : r ^ 2 ≤ r ^ 2 * k := by
    have : r ^ 2 * 1 ≤ r ^ 2 * k := mul_le_mul_of_nonneg_left hk1 hr2nonneg
    simpa using this
  refine ⟨?_, hLlt, ?_⟩
  · linarith
  · linarith

/-- Natural-number form of the bound: if `3 ≤ p` and `r² ∣ Lnat p`, then
`r² ≤ Lnat p < p³`, hence `r² < p³`. -/
theorem r2_sq_le_Lnat_lt_cube {p r : ℕ} (hp : 3 ≤ p) (hdvd : r ^ 2 ∣ Lnat p) :
    r ^ 2 ≤ Lnat p ∧ Lnat p < p ^ 3 ∧ r ^ 2 < p ^ 3 := by
  obtain ⟨k, hk⟩ := hdvd
  have hpos := Lnat_pos p hp
  have hk1 : 1 ≤ k := by
    have : 0 < r ^ 2 * k := by
      rw [← hk]
      exact hpos
    have : 0 < k := Nat.pos_of_mul_pos_left this
    omega
  have hle : r ^ 2 ≤ Lnat p := by
    have : r ^ 2 * 1 ≤ r ^ 2 * k := Nat.mul_le_mul_left _ hk1
    simpa [hk] using this
  have hLt : Lnat p < p ^ 3 := by
    have hcoe := Lnat_coe p hp
    have hLlt := L_lt_cube (p : ℤ)
    have : (Lnat p : ℤ) < (p : ℤ) ^ 3 := by simpa [hcoe] using hLlt
    exact_mod_cast this
  exact ⟨hle, hLt, lt_of_le_of_lt hle hLt⟩

/-- Divisibility closes `r ≥ p^{3/2}` in integer form: `p³ ≤ r²` is
impossible once `3 ≤ p` and `r² ∣ L(p)`. -/
theorem r2_closes_ge_three_halves {p r : ℤ}
    (hp : 3 ≤ p) (hdvd : r ^ 2 ∣ L p) : ¬ p ^ 3 ≤ r ^ 2 := by
  have h := r2_sq_le_L_lt_cube hp hdvd
  linarith

/-- Natural-number form of the closure: `p³ ≤ r²` is impossible once
`3 ≤ p` and `r² ∣ Lnat p`. -/
theorem r2_closes_ge_three_halves_nat {p r : ℕ}
    (hp : 3 ≤ p) (hdvd : r ^ 2 ∣ Lnat p) : ¬ p ^ 3 ≤ r ^ 2 := by
  have h := r2_sq_le_Lnat_lt_cube hp hdvd
  omega

/-- The same closure in real form: if `3 ≤ p`, `0 ≤ r` and `r² ∣ L(p)`,
then it is not the case that `p^{3/2} ≤ r`. -/
theorem r2_closes_ge_three_halves_real {p r : ℤ}
    (hp : 3 ≤ p) (_hr : 0 ≤ r) (hdvd : r ^ 2 ∣ L p) :
    ¬ ((p : ℝ) ^ ((3 : ℝ) / 2) ≤ (r : ℝ)) := by
  intro h
  have hp0ℤ : (0 : ℤ) ≤ p := le_trans (by norm_num : (0 : ℤ) ≤ 3) hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0ℤ
  have hpow0 : 0 ≤ (p : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hp0 _
  have hsq : ((p : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (r : ℝ) ^ 2 :=
    pow_le_pow_left₀ hpow0 h 2
  have hpow3 : ((p : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (p : ℝ) ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
    norm_num
  have hp3 : (p : ℝ) ^ (3 : ℝ) = (p ^ 3 : ℝ) := by
    rw [Real.rpow_ofNat]
  have hr2 : (r : ℝ) ^ 2 = (r ^ 2 : ℝ) := by
    simp [pow_two]
  have : (p ^ 3 : ℝ) ≤ (r ^ 2 : ℝ) := by
    rw [← hp3, ← hr2, ← hpow3]
    exact hsq
  have : p ^ 3 ≤ r ^ 2 := by exact_mod_cast this
  exact r2_closes_ge_three_halves hp hdvd this

/-- R2 shape used in this repo and in `HenselNarrow`: if
`N = r³ s = p²q + 12` and the totient jump
`P = r²(r-1)(s-1) = p(p-1)(q-1)+12` hold and `3 ≤ p`, then
`r² ≤ L(p) < p³`, hence `r² < p³`. Combined with the closure theorems,
this rules out `r ≥ p^{3/2}`. -/
theorem r2_form_sq_lt_cube {p q r s : ℤ}
    (hp : 3 ≤ p)
    (hN : p ^ 2 * q + 12 = r ^ 3 * s)
    (hP : p * (p - 1) * (q - 1) + 12 = r ^ 2 * (r - 1) * (s - 1)) :
    r ^ 2 ≤ L p ∧ L p < p ^ 3 ∧ r ^ 2 < p ^ 3 :=
  r2_sq_le_L_lt_cube hp (r2_dvd_L p q r s hN hP)

/-- Sanity fact: `L(7) = 282`. -/
theorem L_seven : L 7 = 282 := by
  unfold L
  norm_num

/-- Sanity fact: `L(7) = 282 < 19² = 361`. -/
theorem L_seven_lt_19_sq : L 7 < 19 ^ 2 ∧ 19 ^ 2 = 361 ∧ L 7 = 282 := by
  unfold L
  norm_num

/-! ### Bound-form corollaries (names kept from the earlier bound-only module)

These keep the `p ≥ 5`, `r ≠ 0` statements that the earlier merged R2 bound module
proved, now derived from the sharper `L_pos_of_ge_three` and `L_lt_cube`. They are a bound,
not a closure: the strip `p < r < p^{3/2}` outside the narrow Hensel window (wide R2) is
not closed here. -/

/-- `0 < L(p)` for every integer `p ≥ 5` (corollary of `L_pos_of_ge_three`). -/
theorem L_pos (p : ℤ) (hp : p ≥ 5) : 0 < L p :=
  L_pos_of_ge_three p (by omega)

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
