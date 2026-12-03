/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Tactic

/-!
# ResidualArith.GeneralCeiling: the general ceiling identity

Closed forms (the repository convention, see `PhiSigmaBox/RealBoxDefs.lean`): for `n = p²q`,
`σ(n) + 12 = (1 + p + p²)(1 + q) + 12` and `n + 12 = p²q + 12`. With
`A_p(q) = (1 + p + p²)(1 + q) + 12`, `B_p(q) = p²q + 12`,
`C_p = p⁴ + p³ + p² - 12p - 12`:

  `A(q₀) B(q) - B(q₀) A(q) = C_p (q - q₀)`,

and `C_p > 0` for `p ≥ 3` (in particular for every odd prime). For `p = 7`, `q₀ = 147`:
`2816 (49q + 12) = 2405 (57 (q + 1) + 12) + 899 (q - 147)`.

A second, equivalent packaging uses constant coefficients
`A_p = 3p⁴ + 3p³ + 4p² + p + 13`, `B_p = 3p⁴ + 12` and the same `C_p`:

  `A_p (p²q + 12) = B_p ((p² + p + 1)(q + 1) + 12) + C_p (q - 3p²)`.

This is a pure polynomial identity over `ℤ` (no restriction on `p` or `q`).
For `p ≥ 3` and `q ≥ 3p²` it yields the ceiling inequality
`((p²+p+1)(q+1)+12) B_p ≤ A_p (p²q+12)`, using `C_p > 0`. At `p = 7` the
coefficients are `3 · (2816, 2405, 899)`, so the identity is three times
`p7_ceiling_specialization`. This is a ceiling inequality, not a residual
closure; it proves nothing about `BoxEmpty`.

Pure arithmetic over `ℤ`. The residual remains open.
-/

namespace ResidualArith

/-- `A_p(q) = (1 + p + p²)(1 + q) + 12`. -/
def ceilA (p q : ℤ) : ℤ := (1 + p + p ^ 2) * (1 + q) + 12

/-- `B_p(q) = p²q + 12`. -/
def ceilB (p q : ℤ) : ℤ := p ^ 2 * q + 12

/-- `C_p = p⁴ + p³ + p² - 12p - 12`. -/
def ceilC (p : ℤ) : ℤ := p ^ 4 + p ^ 3 + p ^ 2 - 12 * p - 12

/-- **General ceiling identity.** -/
theorem ceiling_identity (p q₀ q : ℤ) :
    ceilA p q₀ * ceilB p q - ceilB p q₀ * ceilA p q = ceilC p * (q - q₀) := by
  unfold ceilA ceilB ceilC; ring

/-- `C_p > 0` for `p ≥ 3`. -/
theorem ceilC_pos {p : ℤ} (hp : 3 ≤ p) : 0 < ceilC p := by
  unfold ceilC
  nlinarith [mul_pos (by omega : (0:ℤ) < p) (by omega : (0:ℤ) < p), sq_nonneg p,
    mul_nonneg (by omega : (0:ℤ) ≤ p - 3) (by omega : (0:ℤ) ≤ p),
    mul_nonneg (mul_nonneg (by omega : (0:ℤ) ≤ p - 3) (by omega : (0:ℤ) ≤ p)) (by omega : (0:ℤ) ≤ p),
    mul_nonneg (mul_nonneg (mul_nonneg (by omega : (0:ℤ) ≤ p - 3) (by omega : (0:ℤ) ≤ p))
      (by omega : (0:ℤ) ≤ p)) (by omega : (0:ℤ) ≤ p)]

/-- `C_p > 0` for every odd `p ≥ 3` (oddness is not needed; `p ≥ 3` suffices). -/
theorem ceilC_pos_odd {p : ℤ} (hp : 3 ≤ p) (_hodd : Odd p) : 0 < ceilC p := ceilC_pos hp

/-- Monotonicity form: for `q₀ ≤ q` and `p ≥ 3`, `B(q₀) A(q) ≤ A(q₀) B(q)`. -/
theorem ceiling_le {p q₀ q : ℤ} (hp : 3 ≤ p) (hq : q₀ ≤ q) :
    ceilB p q₀ * ceilA p q ≤ ceilA p q₀ * ceilB p q := by
  have h := ceiling_identity p q₀ q
  have hC := ceilC_pos hp
  nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hq)]

/-- `C_7 = 2697 = 3 · 899`. -/
theorem ceilC_seven : ceilC 7 = 2697 := by unfold ceilC; norm_num

/-- `A_7(147) = 3 · 2816` and `B_7(147) = 3 · 2405`. -/
theorem ceil_seven_147 : ceilA 7 147 = 3 * 2816 ∧ ceilB 7 147 = 3 * 2405 := by
  unfold ceilA ceilB; norm_num

/-- The `p = 7` specialization (`q₀ = 147`). -/
theorem p7_ceiling_specialization (q : ℤ) :
    2816 * (49 * q + 12) = 2405 * (57 * (q + 1) + 12) + 899 * (q - 147) := by ring

/-- The `p = 7` specialization read off the general identity (times `3`). -/
theorem p7_specialization_from_general (q : ℤ) :
    3 * (2816 * (49 * q + 12) - 2405 * (57 * (q + 1) + 12)) = 3 * (899 * (q - 147)) := by
  have h := ceiling_identity 7 147 q
  rw [ceilC_seven] at h
  unfold ceilA ceilB at h
  linarith


/-- Coefficient `A_p = 3p⁴ + 3p³ + 4p² + p + 13` of the shifted ceiling identity. -/
def Ap (p : ℤ) : ℤ := 3 * p ^ 4 + 3 * p ^ 3 + 4 * p ^ 2 + p + 13

/-- Coefficient `B_p = 3p⁴ + 12` of the shifted ceiling identity. -/
def Bp (p : ℤ) : ℤ := 3 * p ^ 4 + 12

/-- General shifted ceiling identity: a pure polynomial identity over `ℤ`.
It holds for every pair of integers `p, q`; the hypotheses `p ≥ 3` and
`q ≥ 3p²` are not used here. This is not a residual closure. -/
theorem shift_ceiling_identity (p q : ℤ) :
    Ap p * (p ^ 2 * q + 12) =
      Bp p * ((p ^ 2 + p + 1) * (q + 1) + 12) + ceilC p * (q - 3 * p ^ 2) := by
  unfold Ap Bp ceilC
  ring

/-- Ceiling inequality, not a residual closure. If `p ≥ 3` and `q ≥ 3p²`, then
`((p²+p+1)(q+1)+12) B_p ≤ A_p (p²q+12)`. The proof uses `C_p > 0` and
`q - 3p² ≥ 0`. It does not close any residual case, and it does not by itself
justify the threshold `q ≥ 3p²` in the paper. -/
theorem shift_ceiling_inequality {p q : ℤ} (hp : 3 ≤ p) (hq : 3 * p ^ 2 ≤ q) :
    ((p ^ 2 + p + 1) * (q + 1) + 12) * Bp p ≤ Ap p * (p ^ 2 * q + 12) := by
  have hid := shift_ceiling_identity p q
  have hprod : 0 ≤ ceilC p * (q - 3 * p ^ 2) :=
    mul_nonneg (ceilC_pos hp).le (sub_nonneg.mpr hq)
  linarith

/-- At `p = 7`, `(A_7, B_7, C_7) = 3 · (2816, 2405, 899)`. -/
theorem p7_shift_coefficients :
    Ap 7 = 3 * 2816 ∧ Bp 7 = 3 * 2405 ∧ ceilC 7 = 3 * 899 := by
  unfold Ap Bp ceilC
  norm_num

/-- The general identity specialized at `p = 7`. -/
theorem p7_shift_identity (q : ℤ) :
    Ap 7 * (49 * q + 12) =
      Bp 7 * (57 * (q + 1) + 12) + ceilC 7 * (q - 147) := by
  have h := shift_ceiling_identity 7 q
  norm_num at h
  exact h

/-- The `p = 7` case of the general identity is three times the existing
`(2816, 2405, 899)` specialization `p7_ceiling_specialization`. -/
theorem p7_shift_is_triple (q : ℤ) :
    Ap 7 * (49 * q + 12) - Bp 7 * (57 * (q + 1) + 12) - ceilC 7 * (q - 147) =
      3 * (2816 * (49 * q + 12) - 2405 * (57 * (q + 1) + 12) - 899 * (q - 147)) := by
  rcases p7_shift_coefficients with ⟨hA, hB, hC⟩
  rw [hA, hB, hC]
  ring

end ResidualArith
