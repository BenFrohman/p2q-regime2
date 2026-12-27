/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import PhiSigmaBox.Formalized
import PhiSigmaBox.RealBoxMain
import PhiSigmaBox.Box79.Main

/-!
# PhiSigmaBox.Semantics: Independent Truth Gate Lock

This module locks the correspondence between the formalized `PhiSigmaBox` closure
(`sigma_p2q`, `phi_rhs_gap`, and the six finite reciprocal boxes under `BoxEmpty`)
and an independent, literal Lean transcription of the v1.6 residual ledger in
`paper/v1.6/residual_ledger_v16.tex`.
-/

namespace PhiSigmaBox.Semantics

open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

/-- Formal statement combining the kernel-checked `PhiSigmaBox` theorems:
`sigma_p2q`, `phi_rhs_gap`, and all six finite reciprocal boxes `BoxEmpty p k` for
`(p, k) ∈ {(7, 6), (7, 7), (7, 8), (7, 9), (71, 6), (71, 7)}`. -/
def formal_claim : Prop :=
  (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → σ 1 (p ^ 2 * q) = (1 + p + p ^ 2) * (1 + q)) ∧
  (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ((p ^ 2 * q + 12 : ℕ) : ℤ) - ((φ (p ^ 2 * q) + 12 : ℕ) : ℤ) = (p : ℤ) * (p + q - 1)) ∧
  (BoxEmpty 7 6 ∧ BoxEmpty 7 7 ∧ BoxEmpty 7 8 ∧ BoxEmpty 7 9 ∧ BoxEmpty 71 6 ∧ BoxEmpty 71 7)

/-- Independent literal transcription of the `PhiSigmaBox` results in
`paper/v1.6/residual_ledger_v16.tex`.

Paper file: `paper/v1.6/residual_ledger_v16.tex`
Paper SHA-256: `f0f344edb27d4d0deb7b5cc72b098c3fe391035ec58316e2550756ec42c1c5c1`
Section: Section `\ref{sec:ledger}`, Theorem `\ref{thm:master-v16}`(I)(a) and Status table

Verbatim English quote:
"The finite reciprocal boxes. These were originally written as the six finite square-free boxes
N = p^2 q r_1 ... r_{k-2} square-free apart from p^2, with
(p, k) in {(7, 6), (7, 7), (7, 8), (7, 9), (71, 6), (71, 7)}.
The square-free condition in this item is dropped. ... All six boxes are kernel-checked empty
and removed from the residual."

Written directly from the mathematical statement using `Nat.divisors`, `Nat.totient`, and
`Nat.primeFactors` without referencing `formal_claim`, `BoxEmpty`, or `Jumps`. -/
def paper_claim : Prop :=
  (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    (∑ d ∈ (p ^ 2 * q).divisors, d) = (p ^ 2 + p + 1) * (q + 1)) ∧
  (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ((p ^ 2 * q + 12 : ℕ) : ℤ) - ((Nat.totient (p ^ 2 * q) + 12 : ℕ) : ℤ) =
      (p : ℤ) * ((p : ℤ) + (q : ℤ) - 1)) ∧
  (∀ pk ∈ ([(7, 6), (7, 7), (7, 8), (7, 9), (71, 6), (71, 7)] : List (ℕ × ℕ)),
    ∀ q : ℕ, q.Prime → pk.1 ≠ q → 3 * pk.1 ^ 2 ≤ q →
      Nat.totient (pk.1 ^ 2 * q + 12) = Nat.totient (pk.1 ^ 2 * q) + 12 →
      (∑ d ∈ (pk.1 ^ 2 * q + 12).divisors, d) = (∑ d ∈ (pk.1 ^ 2 * q).divisors, d) + 12 →
      (pk.1 ^ 2 * q + 12).primeFactors.card ≠ pk.2)

private theorem boxEmpty_iff_divisors (p k : ℕ) (hp : p.Prime) :
    BoxEmpty p k ↔
      ∀ q : ℕ, q.Prime → p ≠ q → 3 * p ^ 2 ≤ q →
        Nat.totient (p ^ 2 * q + 12) = Nat.totient (p ^ 2 * q) + 12 →
        (∑ d ∈ (p ^ 2 * q + 12).divisors, d) = (∑ d ∈ (p ^ 2 * q).divisors, d) + 12 →
        (p ^ 2 * q + 12).primeFactors.card ≠ k := by
  rw [boxEmpty_iff]
  constructor
  · intro h q hq hpq h3 hphi hsig
    apply h q hp hq hpq h3
    refine ⟨hphi, ?_⟩
    rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
    exact hsig
  · intro h q _ hq hpq h3 hJ
    apply h q hq hpq h3 hJ.1
    rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply]
    exact hJ.2

/-- Non-trivial equivalence between `formal_claim` and the independent `paper_claim`. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  have hp7 : Nat.Prime 7 := by decide
  have hp71 : Nat.Prime 71 := by decide
  constructor
  · rintro ⟨hsig, hgap, h76, h77, h78, h79, h716, h717⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p q hp hq hpq
      rw [← ArithmeticFunction.sigma_one_apply, hsig p q hp hq hpq]
      ring
    · intro p q hp hq hpq
      exact hgap p q hp hq hpq
    · intro pk hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (boxEmpty_iff_divisors 7 6 hp7).mp h76
      · exact (boxEmpty_iff_divisors 7 7 hp7).mp h77
      · exact (boxEmpty_iff_divisors 7 8 hp7).mp h78
      · exact (boxEmpty_iff_divisors 7 9 hp7).mp h79
      · exact (boxEmpty_iff_divisors 71 6 hp71).mp h716
      · exact (boxEmpty_iff_divisors 71 7 hp71).mp h717
  · rintro ⟨hsig, hgap, hboxes⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q hp hq hpq
      rw [ArithmeticFunction.sigma_one_apply, hsig p q hp hq hpq]
      ring
    · intro p q hp hq hpq
      exact hgap p q hp hq hpq
    · exact (boxEmpty_iff_divisors 7 6 hp7).mpr (hboxes (7, 6) (by simp))
    · exact (boxEmpty_iff_divisors 7 7 hp7).mpr (hboxes (7, 7) (by simp))
    · exact (boxEmpty_iff_divisors 7 8 hp7).mpr (hboxes (7, 8) (by simp))
    · exact (boxEmpty_iff_divisors 7 9 hp7).mpr (hboxes (7, 9) (by simp))
    · exact (boxEmpty_iff_divisors 71 6 hp71).mpr (hboxes (71, 6) (by simp))
    · exact (boxEmpty_iff_divisors 71 7 hp71).mpr (hboxes (71, 7) (by simp))

/-- Proof of `formal_claim` assembling `sigma_p2q`, `phi_rhs_gap`, and all six `BoxEmpty` theorems. -/
theorem formal_claim_holds : formal_claim :=
  ⟨fun _ _ hp hq hpq => sigma_p2q hp hq hpq,
   fun _ _ hp hq hpq => phi_rhs_gap hp hq hpq,
   ⟨PhiSigmaBox.Real.box_empty_7_6,
    PhiSigmaBox.Real.box_empty_7_7,
    PhiSigmaBox.Real.box_empty_7_8,
    PhiSigmaBox.Real.B79.box_empty_7_9,
    PhiSigmaBox.Real.box_empty_71_6,
    PhiSigmaBox.Real.box_empty_71_7⟩⟩

/-- Public whitelisted theorem for `paper_claim`, transported across `intended_correspondence`. -/
theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end PhiSigmaBox.Semantics
