/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import PhiSigmaBox.Certificate
import PhiSigmaBox.BoxDefs

/-!
# PhiSigmaBox.Formalized: `sigma_p2q`, `phi_rhs_gap` and `BoxEmpty`

Notation: `σ` is `ArithmeticFunction.sigma 1` and `φ` is `Nat.totient`.

Setting: `p ≠ q` primes, `n = p²q`, `N = n + 12`, and the jumps
`φ(N) = φ(n) + 12`, `σ(N) = σ(n) + 12`.

* `sigma_p2q`: `σ(p²q) = (1 + p + p²)(1 + q)`.
* `phi_p2q`: `φ(p²q) = p(p - 1)(q - 1)`, in the closed form `phiForm p q`.
* `Jumps n`: the two jump equations for `n`. `jumps_iff_forms` rewrites them for `n = p²q`
  through `phiForm` and `sigmaForm`.
* `phi_rhs_gap`: the gap between `N = p²q + 12` and the right-hand side `φ(p²q) + 12` of the
  totient jump equals `p(p + q - 1)`.
* `BoxEmpty p k`: the box `(p, k)` (the real Regime 2 box, `N` not required to be square-free)
  contains no solution. Instances are proved in `PhiSigmaBox/RealBox.lean`.

## Choices (the sources do not pin these down)

* `phi_rhs_gap`: the author's source file `PhiSigmaBox/Certificate.lean` is not available, so the
  exact statement of `phi_rhs_gap` is not known. The statement here is the natural gap identity:
  `N - (φ(p²q) + 12) = p(p + q - 1)`, where `N - φ(N)` under the jump equals the same gap
  (`phi_rhs_gap_of_jump`). It is an unconditional identity in `ℤ` (`phi_rhs_gap`), also
  stated without subtraction in `ℕ` (`phi_rhs_gap_nat`).
* `BoxEmpty p k`: the box `(p, k)` is the set of `N = p²q + 12` with `p`, `q` distinct primes,
  `q ≥ 3p²` (the table caption of the box table), both jump equations, and exactly `k` distinct
  prime factors (`ω(N) = k`). `BoxEmpty p k` says there is no such `q`.

  An earlier version also required `N` to be square-free. That made `BoxEmpty p k` vacuous:
  `P2qJumps.no_squarefree` (public repository `p2q-jumps-lean`) proves that `N` is never
  square-free when both jumps hold. The square-free conjunct is dropped, so `BoxEmpty` now
  describes the real Regime 2 box. `ω(N) = k` is kept unchanged: it counts distinct prime
  factors and makes sense for every `N`, square-free or not.

This file only defines `BoxEmpty`. The instances `BoxEmpty 7 6`, `BoxEmpty 7 7`, `BoxEmpty 7 8`,
`BoxEmpty 71 6`, `BoxEmpty 71 7` are proved in `PhiSigmaBox/RealBox.lean` (stated in
`PhiSigmaBox/RealBoxMain.lean`). `BoxEmpty 7 9` is proved as `PhiSigmaBox.Real.B79.box_empty_7_9` in `PhiSigmaBox/Box79/Main.lean`
(merge commit 73b1b8d, PR #20, CI runs 47111117493 and 47187161004, standard axioms only).
-/

namespace PhiSigmaBox

open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

section Primes

variable {p q : ℕ}

/-- `σ(p²q) = (1 + p + p²)(1 + q)` for distinct primes `p, q`. -/
theorem sigma_p2q (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    σ 1 (p ^ 2 * q) = (1 + p + p ^ 2) * (1 + q) :=
  sigma_eq hp hq hpq

/-- `σ(p²q) = sigmaForm p q`. -/
theorem sigma_p2q_eq_sigmaForm (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    σ 1 (p ^ 2 * q) = sigmaForm p q :=
  sigma_eq hp hq hpq

/-- `φ(p²q) = p(p - 1)(q - 1)` for distinct primes `p, q`. -/
theorem phi_p2q (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    φ (p ^ 2 * q) = p * (p - 1) * (q - 1) :=
  totient_eq hp hq hpq

/-- `φ(p²q) = phiForm p q`. -/
theorem phi_p2q_eq_phiForm (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    φ (p ^ 2 * q) = phiForm p q :=
  totient_eq hp hq hpq

/-- The gap between `N = p²q + 12` and the right-hand side `φ(p²q) + 12` of the totient jump
equation is `p(p + q - 1)`, in `ℤ`. -/
theorem phi_rhs_gap (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((p ^ 2 * q + 12 : ℕ) : ℤ) - ((φ (p ^ 2 * q) + 12 : ℕ) : ℤ) = (p : ℤ) * (p + q - 1) := by
  have h1 : 1 ≤ p := hp.one_lt.le
  have h2 : 1 ≤ q := hq.one_lt.le
  rw [phi_p2q hp hq hpq]
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  ring

/-- `phi_rhs_gap` without subtraction: `φ(p²q) + 12 + p(p + q) = p²q + 12 + p`. -/
theorem phi_rhs_gap_nat (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    φ (p ^ 2 * q) + 12 + p * (p + q) = p ^ 2 * q + 12 + p := by
  have h := phi_rhs_gap hp hq hpq
  have h' : ((φ (p ^ 2 * q) + 12 + p * (p + q) : ℕ) : ℤ) = ((p ^ 2 * q + 12 + p : ℕ) : ℤ) := by
    push_cast at h ⊢
    linear_combination (-1 : ℤ) * h
  exact_mod_cast h'

end Primes

/-- The two jump equations of length `12` for `n`: `φ(n + 12) = φ(n) + 12` and
`σ(n + 12) = σ(n) + 12`. -/
def Jumps (n : ℕ) : Prop :=
  φ (n + 12) = φ n + 12 ∧ σ 1 (n + 12) = σ 1 n + 12

/-- For `n = p²q`, the jump equations in terms of the closed forms `phiForm` and `sigmaForm`. -/
theorem jumps_iff_forms {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Jumps (p ^ 2 * q) ↔
      φ (p ^ 2 * q + 12) = phiForm p q + 12 ∧ σ 1 (p ^ 2 * q + 12) = sigmaForm p q + 12 := by
  unfold Jumps
  rw [phi_p2q_eq_phiForm hp hq hpq, sigma_p2q_eq_sigmaForm hp hq hpq]

/-- Under the totient jump equation, `N - φ(N) = p(p + q - 1)` for `N = p²q + 12`. -/
theorem phi_rhs_gap_of_jump {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : φ (p ^ 2 * q + 12) = φ (p ^ 2 * q) + 12) :
    ((p ^ 2 * q + 12 : ℕ) : ℤ) - (φ (p ^ 2 * q + 12) : ℤ) = (p : ℤ) * (p + q - 1) := by
  rw [h]
  exact phi_rhs_gap hp hq hpq

/-- The box `(p, k)` (the real Regime 2 box): there is **no** prime `q ≠ p` with `q ≥ 3p²` such
that `p²q` satisfies both jump equations and `N = p²q + 12` has exactly `k` distinct prime
factors. `N` is not required to be square-free. -/
def BoxEmpty (p k : ℕ) : Prop :=
  ¬ ∃ q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 3 * p ^ 2 ≤ q ∧ Jumps (p ^ 2 * q) ∧
    (p ^ 2 * q + 12).primeFactors.card = k

/-- Unfolding `BoxEmpty`: every candidate `q` fails one of the box conditions. -/
theorem boxEmpty_iff (p k : ℕ) :
    BoxEmpty p k ↔ ∀ q : ℕ, p.Prime → q.Prime → p ≠ q → 3 * p ^ 2 ≤ q → Jumps (p ^ 2 * q) →
      (p ^ 2 * q + 12).primeFactors.card ≠ k := by
  unfold BoxEmpty
  constructor
  · intro h q hp hq hpq h3 hJ hk
    exact h ⟨q, hp, hq, hpq, h3, hJ, hk⟩
  · rintro h ⟨q, hp, hq, hpq, h3, hJ, hk⟩
    exact h q hp hq hpq h3 hJ hk

end PhiSigmaBox
