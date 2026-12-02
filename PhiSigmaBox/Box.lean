/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import PhiSigmaBox.Certificate
import PhiSigmaBox.BoxDefs
import PhiSigmaBox.DemoCert

/-!
# PhiSigmaBox.Box: soundness of the reflection box checker

`checkBox_sound` is proved once, for every decidable property
`Q : ℕ → ℕ → ℕ → ℕ → Bool` and every box:

  `checkBox Q pLo pHi qLo qHi = true` →
  for all distinct primes `p, q` with `pLo ≤ p ≤ pHi`, `qLo ≤ q ≤ qHi`,
  `Q p q (σ (p²q)) (φ (p²q)) = true`.

The checker evaluates `σ` and `φ` through the closed forms `sigmaForm`, `phiForm`; soundness
transports them back with `sigma_eq` and `totient_eq` from `PhiSigmaBox/Certificate.lean`.
Instance certificates are `checkBox Q … = true` proved by `decide +kernel` in a core-only file.

**Gap (documented, not filled):** the jump equations and the exact target reciprocal sum from
Ben's ledger have not been supplied. `Q` is therefore a parameter, and no ledger property is
encoded. The only instance here, `demoQ` (`φ(N) σ(N) < N²`), exercises the checker and is not
part of the residual.
-/

namespace PhiSigmaBox

open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

/-- `isPrimeB` decides `Nat.Prime`. -/
theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm2 hmn hdvd => ?_⟩
    rcases h m hmn with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hmn => ?_⟩
    by_cases hm2 : m < 2
    · exact Or.inl hm2
    · exact Or.inr fun hmod => h m (by omega) hmn (Nat.dvd_of_mod_eq_zero hmod)

/-- Soundness of the box checker, for every property `Q` and every box. -/
theorem checkBox_sound {Q : ℕ → ℕ → ℕ → ℕ → Bool} {pLo pHi qLo qHi : ℕ}
    (h : checkBox Q pLo pHi qLo qHi = true) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp1 : pLo ≤ p) (hp2 : p ≤ pHi) (hq1 : qLo ≤ q) (hq2 : q ≤ qHi) :
    Q p q (σ 1 (p ^ 2 * q)) (φ (p ^ 2 * q)) = true := by
  simp only [checkBox, List.all_eq_true, List.mem_range] at h
  have h2 := h p (by omega) q (by omega)
  have hg : boxGuard pLo qLo p q = true := by
    simp [boxGuard, hp1, hq1, (isPrimeB_iff p).2 hp, (isPrimeB_iff q).2 hq, hpq]
  have h3 : Q p q (sigmaForm p q) (phiForm p q) = true := by
    rw [hg] at h2
    simpa using h2
  rw [sigma_eq hp hq hpq, totient_eq hp hq hpq]
  exact h3

/-- The demonstration certificate, transported to `σ` and `φ`:
for distinct primes `p, q ≤ 60`, `φ(p²q) σ(p²q) < (p²q)²`. -/
theorem demo_phi_sigma_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp60 : p ≤ 60) (hq60 : q ≤ 60) :
    φ (p ^ 2 * q) * σ 1 (p ^ 2 * q) < (p ^ 2 * q) ^ 2 := by
  have h := checkBox_sound demo_cert hp hq hpq hp.two_le hp60 hq.two_le hq60
  simpa [demoQ] using h

end PhiSigmaBox
