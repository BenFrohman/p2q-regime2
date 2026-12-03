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

Pure arithmetic over `ℤ`. It proves nothing about `BoxEmpty`; the residual remains open.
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

end ResidualArith
