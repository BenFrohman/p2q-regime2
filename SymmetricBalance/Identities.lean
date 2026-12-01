/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Tactic

/-!
# Conjecture3.Regime2: the `N = r^3 V` symmetric-function identities

Setting: `N = r^3 V = p^2 q + 12`, with `V = w₁ w₂ w₃` a product of three distinct primes coprime to `r`,
`e₁ = w₁ + w₂ + w₃`, `e₂ = w₁ w₂ + w₁ w₃ + w₂ w₃`.  The multiplicative jump equations
`φ(N) = φ(p^2 q) + 12` and `σ(N) = σ(p^2 q) + 12` become, using `φ(V) = V - e₂ + e₁ - 1` and
`σ(V) = V + e₂ + e₁ + 1`, the hypotheses `hN`, `hphi`, `hsig` below.

* `r3V_exact_e1_balance`, `r3V_exact_e2_balance`: exact cleared-denominator expressions for
  `e₁` and `e₂`.  The left-hand sides are the ones in the author's draft.  The right-hand sides
  and the `linear_combination` coefficients were recomputed by exact polynomial algebra (the draft's
  right-hand sides did not follow from the hypotheses).
* `r3V_forces_r_sq_dvd_L`: `r^2 ∣ L(p) = p^3 - p^2 - 12`.  The witness is
  `(p - 1) r V - p (r - 1) φ(V)`.

These are identities over `ℤ`; the asymptotic expansions in the paper are not formalized here.
-/

namespace Conjecture3.Regime2

/-- Exact cleared-denominator expression for `e1`. -/
theorem r3V_exact_e1_balance
    {p q r V e₁ e₂ : ℤ}
    (hN : r ^ 3 * V = p ^ 2 * q + 12)
    (hphi : r ^ 2 * (r - 1) * (V - e₂ + e₁ - 1) = p * (p - 1) * (q - 1) + 12)
    (hsig : (r ^ 3 + r ^ 2 + r + 1) * (V + e₂ + e₁ + 1) = (p ^ 2 + p + 1) * (q + 1) + 12) :
    2 * p ^ 2 * r ^ 2 * (r - 1) * (r ^ 3 + r ^ 2 + r + 1) * e₁ =
      (r ^ 2 * (p ^ 2 * r ^ 2 + p ^ 2 * r + 2 * p ^ 2 - 2 * p * r ^ 3 - p * r ^ 2 - p * r + r ^ 4 - r ^ 3)) * V +
      (-2 * p ^ 4 * r ^ 2 - p ^ 4 * r - p ^ 4 + 2 * p ^ 3 * r ^ 3 + p ^ 3 * r + p ^ 3 + p ^ 2 * r ^ 3
        - p ^ 2 * r ^ 2 + 24 * p * r ^ 2 + 12 * p * r + 12 * p - 12 * r ^ 3 + 12 * r ^ 2) := by
  linear_combination
    (p ^ 2 * (r ^ 3 + r ^ 2 + r + 1)) * hphi +
    (p ^ 2 * r ^ 2 * (r - 1)) * hsig +
    (-2 * p ^ 2 * r ^ 3 - p ^ 2 * r - p ^ 2 + 2 * p * r ^ 2 + p * r + p - r ^ 3 + r ^ 2) * hN

/-- Exact cleared-denominator expression for `e2`. -/
theorem r3V_exact_e2_balance
    {p q r V e₁ e₂ : ℤ}
    (hN : r ^ 3 * V = p ^ 2 * q + 12)
    (hphi : r ^ 2 * (r - 1) * (V - e₂ + e₁ - 1) = p * (p - 1) * (q - 1) + 12)
    (hsig : (r ^ 3 + r ^ 2 + r + 1) * (V + e₂ + e₁ + 1) = (p ^ 2 + p + 1) * (q + 1) + 12) :
    2 * p ^ 2 * r ^ 2 * (r - 1) * (r ^ 3 + r ^ 2 + r + 1) * e₂ =
      (-r ^ 3 * (2 * p ^ 2 * r ^ 2 + p ^ 2 * r + p ^ 2 - 2 * p * r ^ 3 - p * r - p - r ^ 3 + r ^ 2)) * V +
      (2 * p ^ 4 * r ^ 3 + p ^ 4 * r + p ^ 4 - 2 * p ^ 3 * r ^ 2 - p ^ 3 * r - p ^ 3
        - 2 * p ^ 2 * r ^ 6 + p ^ 2 * r ^ 3 + p ^ 2 * r ^ 2 - 24 * p * r ^ 3 - 12 * p * r - 12 * p
        - 12 * r ^ 3 + 12 * r ^ 2) := by
  linear_combination
    (-p ^ 2 * (r ^ 3 + r ^ 2 + r + 1)) * hphi +
    (p ^ 2 * r ^ 2 * (r - 1)) * hsig +
    (2 * p ^ 2 * r ^ 2 + p ^ 2 * r + p ^ 2 - 2 * p * r ^ 3 - p * r - p - r ^ 3 + r ^ 2) * hN

/-- `r^2 ∣ L(p)` from `N = r^3 V = p^2 q + 12` and the totient jump, for any `φ(V)`. -/
theorem r3V_forces_r_sq_dvd_L
    {p q r V phiV : ℤ}
    (hN : r ^ 3 * V = p ^ 2 * q + 12)
    (hphi : r ^ 2 * (r - 1) * phiV = p * (p - 1) * (q - 1) + 12) :
    r ^ 2 ∣ p ^ 3 - p ^ 2 - 12 := by
  refine ⟨(p - 1) * r * V - p * (r - 1) * phiV, ?_⟩
  linear_combination p * hphi - (p - 1) * hN

end Conjecture3.Regime2
