/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Tactic

/-!
# ResidualArith.EliminationInvariants: linear elimination invariants for `n = p²q`

With `N = p²q + 12`, `P = p(p-1)(q-1) + 12` (the value of `φ` at the jump) and
`S = (1 + p + p²)(1 + q) + 12` (the value of `σ` at the jump):

* `(p - 1) N - p P = p³ - p² - 12 = L(p)`;
* `p² S - (p² + p + 1) N = p⁴ + p³ + p² - 12p - 12 = C_p`.

**Constants.** The task summary lists the right-hand sides as `p² - 13p - 12` and
`p⁴ + p³ + 13p² - 12p - 12`. Those are not the values of these two expressions at
`N, P, S` as defined here (see `stated_elim1_ne`, `stated_elim2_ne`: the constants
differ). The identities below are the ones the kernel proves; they are the same relations the
certified search `PhiSigmaBox/RealBoxDefs.lean` uses
(`p φ(N) + L(p) = (p - 1) N`, `p² σ(N) = (1 + p + p²) N + C(p)`).

For `p = 7`: `49 S = 57 N + 2697`, hence `3 ∣ S`. (`7 ∤ N` is automatic since
`N ≡ 12 mod 7`.)

Pure arithmetic. The residual remains open.
-/

namespace ResidualArith

/-- `N = p²q + 12`. -/
def Nn (p q : ℤ) : ℤ := p ^ 2 * q + 12

/-- `P = p(p-1)(q-1) + 12`. -/
def Pp (p q : ℤ) : ℤ := p * (p - 1) * (q - 1) + 12

/-- `S = (1 + p + p²)(1 + q) + 12`. -/
def Ss (p q : ℤ) : ℤ := (1 + p + p ^ 2) * (1 + q) + 12

/-- `(p - 1) N - p P = p³ - p² - 12`. -/
theorem elim_phi (p q : ℤ) : (p - 1) * Nn p q - p * Pp p q = p ^ 3 - p ^ 2 - 12 := by
  unfold Nn Pp; ring

/-- `p² S - (p² + p + 1) N = p⁴ + p³ + p² - 12p - 12`. -/
theorem elim_sigma (p q : ℤ) :
    p ^ 2 * Ss p q - (p ^ 2 + p + 1) * Nn p q = p ^ 4 + p ^ 3 + p ^ 2 - 12 * p - 12 := by
  unfold Ss Nn; ring

/-- The constants quoted in the task summary do not equal the kernel's, for `p ≥ 3`. -/
theorem stated_elim1_ne {p : ℤ} (hp : 3 ≤ p) : p ^ 3 - p ^ 2 - 12 ≠ p ^ 2 - 13 * p - 12 := by
  intro h
  nlinarith [mul_pos (by omega : (0:ℤ) < p) (by omega : (0:ℤ) < p)]

/-- Second quoted constant differs by `12 p²`. -/
theorem stated_elim2_ne {p : ℤ} (hp : 3 ≤ p) :
    p ^ 4 + p ^ 3 + p ^ 2 - 12 * p - 12 ≠ p ^ 4 + p ^ 3 + 13 * p ^ 2 - 12 * p - 12 := by
  intro h
  nlinarith [mul_pos (by omega : (0:ℤ) < p) (by omega : (0:ℤ) < p)]

/-- `p = 7`: `6 N - 7 P = 282`. -/
theorem elim_phi_seven (q : ℤ) : 6 * Nn 7 q - 7 * Pp 7 q = 282 := by
  have := elim_phi 7 q; norm_num at this; linarith

/-- `p = 7`: `49 S - 57 N = 2697`. -/
theorem elim_sigma_seven (q : ℤ) : 49 * Ss 7 q - 57 * Nn 7 q = 2697 := by
  have := elim_sigma 7 q; norm_num at this; linarith

/-- `p = 7`: `3 ∣ S`, for every `q` (so in particular when `7 ∤ N`). -/
theorem three_dvd_S_seven (q : ℤ) : (3 : ℤ) ∣ Ss 7 q := by
  have h := elim_sigma_seven q
  have h57 : (3 : ℤ) ∣ 57 * Nn 7 q := ⟨19 * Nn 7 q, by ring⟩
  have h2697 : (3 : ℤ) ∣ 2697 := ⟨899, by norm_num⟩
  have h49 : (3 : ℤ) ∣ 49 * Ss 7 q := by
    have : 49 * Ss 7 q = 57 * Nn 7 q + 2697 := by linarith
    rw [this]; exact dvd_add h57 h2697
  omega

/-- `7 ∤ N` for `p = 7`. -/
theorem seven_not_dvd_N (q : ℤ) : ¬ (7 : ℤ) ∣ Nn 7 q := by
  unfold Nn
  intro ⟨k, hk⟩
  omega

end ResidualArith
