/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.Basic
import Regime2.CheckerDefs

/-!
# Kernel-checkable finite checker for `1 ≤ d ≤ 4492` and its soundness

No `Nat.sqrt`, `Nat.Prime` or `^` inside the checker (they reduce slowly in the kernel).
The square root is a fuelled Newton iteration whose output is never trusted: the checker itself
re-verifies the bracket `S*S ≤ D < (S+1)*(S+1)`, and soundness uses only the bracket.
The only strip candidates the checker lets through are `r = 6` and `r = 49` (both composite);
these are excluded in the main theorem from `Nat.Prime r.toNat`.
-/

namespace Conjecture3.Regime2

theorem deltaFast_eq (m d : ℤ) : deltaFast m d = Delta m d := by
  unfold deltaFast Delta
  ring

theorem rootOK_sound (m d num r : ℤ) (hm : 1 ≤ m) (h : num = 2 * m * r)
    (hc : rootOK m d num = true) (h1 : 0 < r - d) (h2 : d ^ 2 < 15 * (r - d)) :
    r = 6 ∨ r = 49 := by
  have hmod : num % (2 * m) = 0 := by
    rw [h]
    exact Int.mul_emod_right (2 * m) r
  have hdiv : num / (2 * m) = r := by
    rw [h]
    exact Int.mul_ediv_cancel_left r (by omega)
  unfold rootOK at hc
  rw [hmod, hdiv] at hc
  have e0 : ¬ ((0 : ℤ) ≠ 0) := fun h0 => h0 rfl
  have e1 : ¬ (r - d ≤ 0) := by omega
  have e2 : ¬ (15 * (r - d) ≤ d * d) := by nlinarith
  simp only [rootR, Bool.or_eq_true, decide_eq_true_eq] at hc
  by_contra hne
  push_neg at hne
  obtain ⟨e3, e4⟩ := hne
  tauto

theorem checkWith_sound (m d S s : ℤ) (hc : checkWith m d S = true) (hs : s ^ 2 = Delta m d) :
    rootOK m d (3 * d * d + 2 * d + s) = true := by
  unfold checkWith at hc
  rw [deltaFast_eq] at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
  rw [← hs] at h1 h2 h3
  have e : |s| * |s| = s ^ 2 := by rw [← sq, sq_abs]
  have ha : S ≤ |s| := by
    by_contra h
    push_neg at h
    have : |s| * |s| < S * S := mul_self_lt_mul_self (abs_nonneg s) h
    linarith
  have hb : |s| < S + 1 := by
    by_contra h
    push_neg at h
    have : (S + 1) * (S + 1) ≤ |s| * |s| := mul_self_le_mul_self (by linarith) h
    linarith
  have hS : |s| = S := le_antisymm (Int.lt_add_one_iff.mp hb) ha
  have hsq : S * S = s ^ 2 := by rw [← hS, e]
  rcases h3 with hf | ⟨hr1, hr2⟩
  · exact absurd hsq hf
  · rcases abs_choice s with h | h
    · rw [h] at hS
      rw [hS]
      exact hr1
    · have hs' : s = -S := by linarith
      rw [hs', show 3 * d * d + 2 * d + -S = 3 * d * d + 2 * d - S by ring]
      exact hr2

theorem checkPair_sound (m d s r : ℤ) (hm : 1 ≤ m) (hs : s ^ 2 = Delta m d)
    (hnum : 3 * d ^ 2 + 2 * d + s = 2 * m * r) (hc : checkPair m d = true)
    (h1 : 0 < r - d) (h2 : d ^ 2 < 15 * (r - d)) : r = 6 ∨ r = 49 := by
  unfold checkPair at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hneg | hw
  · rw [deltaFast_eq, ← hs] at hneg
    nlinarith [sq_nonneg s]
  · have hroot := checkWith_sound m d _ s hw hs
    exact rootOK_sound m d _ r hm (by rw [← hnum]; ring) hroot h1 h2

theorem checkRange_sound (m lo : ℤ) :
    ∀ (n k : ℕ), checkRange m lo n = true → k < n → checkPair m (lo + k) = true
  | 0, k, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, h, hk => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hk' : k < n
    · exact checkRange_sound m lo n k h.2 hk'
    · have hkn : k = n := by omega
      subst hkn
      exact h.1

theorem of_cert {m lo : ℤ} {n : ℕ} (h : checkRange m lo n = true) (d : ℤ) (h1 : lo ≤ d)
    (h2 : d < lo + n) : checkPair m d = true := by
  have := checkRange_sound m lo n (d - lo).toNat h (by omega)
  rwa [show lo + ((d - lo).toNat : ℤ) = d by omega] at this

end Conjecture3.Regime2
