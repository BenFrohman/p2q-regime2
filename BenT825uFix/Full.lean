/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import Regime2.Main

/-!
# Ben's t825u file, corrected so that it builds

Source: `ben_t825u/body_verbatim.lean` (sha256 318168418f78…), kept unchanged on the box.
Ben's definitions `L`, `Q`, `Delta`, `Delta9` and `checkSmallRange` are verbatim. Ben's statements of
`delta9_not_sq_large`, `checkSmallRange_true` and `regime2_narrow_hensel_strip_empty` are verbatim.
Only proofs changed (see `docs/T825U_FIX.md`).

* The finite range `d ≤ 4492` is closed with the kernel-checked certificates
  `Conjecture3.Regime2.allPairs` / `checkPair_sound` (fuelled Newton square root re-verified by a
  bracket, no `Nat.sqrt` or `Nat.Prime` inside the checker; checked by `decide +kernel` in the kernel).
* `checkSmallRange_true` (Ben's own Boolean checker, definition unchanged) is now proved AFTER the
  main theorem, as a corollary of it, instead of by `decide` (which cannot evaluate `Nat.sqrt` /
  `Nat.Prime` in the kernel).

`h_strip : (r - p) ^ 2 < 15 * p` is a HYPOTHESIS of the main theorem. It is not derived here. The
wide case and the residual remain open.
-/

namespace Conjecture3.BenT825uFix

def L (p : ℤ) : ℤ := p ^ 3 - p ^ 2 - 12

def Q (m d : ℤ) : ℤ :=
  9 * d ^ 2 + (6 - 2 * m) * d + ((36 - 36 * m) - (6 - 2 * m) ^ 2) / 18

def Delta (m d : ℤ) : ℤ :=
  (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12)

def Delta9 (m d : ℤ) : ℤ := 9 * Delta m d

set_option maxHeartbeats 4000000 in
lemma delta9_not_sq_large (m d : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 45) (hd : 4493 ≤ d) :
    (Q m d - 1) ^ 2 < Delta9 m d ∧ Delta9 m d < (Q m d + 1) ^ 2 ∧ Delta9 m d ≠ (Q m d) ^ 2 := by
  interval_cases m <;> dsimp [Q, Delta9, Delta] <;> refine ⟨?_, ?_, ?_⟩ <;> first | nlinarith | skip
  · -- m = 23
    intro h
    have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
    rcases le_or_gt d 5322 with h1 | h1
    · have h2 : (0 : ℤ) ≤ 5322 - d := by linarith
      nlinarith [mul_nonneg h0 h2]
    · have h2 : (0 : ℤ) ≤ d - 5323 := by linarith
      nlinarith [mul_nonneg h2 h2, h2]
  · -- m = 28
    intro h
    have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
    rcases le_or_gt d 9652 with h1 | h1
    · have h2 : (0 : ℤ) ≤ 9652 - d := by linarith
      nlinarith [mul_nonneg h0 h2]
    · have h2 : (0 : ℤ) ≤ d - 9653 := by linarith
      nlinarith [mul_nonneg h2 h2, h2]
  · -- m = 32
    intro h
    have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
    rcases le_or_gt d 14444 with h1 | h1
    · have h2 : (0 : ℤ) ≤ 14444 - d := by linarith
      nlinarith [mul_nonneg h0 h2]
    · have h2 : (0 : ℤ) ≤ d - 14445 := by linarith
      nlinarith [mul_nonneg h2 h2, h2]
  · -- m = 35
    intro h
    have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
    rcases le_or_gt d 4738 with h1 | h1
    · have h2 : (0 : ℤ) ≤ 4738 - d := by linarith
      nlinarith [mul_nonneg h0 h2]
    · have h2 : (0 : ℤ) ≤ d - 4739 := by linarith
      nlinarith [mul_nonneg h2 h2, h2]
  · -- m = 37
    intro h
    have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
    rcases le_or_gt d 22374 with h1 | h1
    · have h2 : (0 : ℤ) ≤ 22374 - d := by linarith
      nlinarith [mul_nonneg h0 h2]
    · have h2 : (0 : ℤ) ≤ d - 22375 := by linarith
      nlinarith [mul_nonneg h2 h2, h2]
  · -- m = 41
    intro h
    have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
    rcases le_or_gt d 30478 with h1 | h1
    · have h2 : (0 : ℤ) ≤ 30478 - d := by linarith
      nlinarith [mul_nonneg h0 h2]
    · have h2 : (0 : ℤ) ≤ d - 30479 := by linarith
      nlinarith [mul_nonneg h2 h2, h2]
  · -- m = 43
    intro h
    have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
    rcases le_or_gt d 8803 with h1 | h1
    · have h2 : (0 : ℤ) ≤ 8803 - d := by linarith
      nlinarith [mul_nonneg h0 h2]
    · have h2 : (0 : ℤ) ≤ d - 8804 := by linarith
      nlinarith [mul_nonneg h2 h2, h2]
  · -- m = 44
    intro h
    have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
    rcases le_or_gt d 9433 with h1 | h1
    · have h2 : (0 : ℤ) ≤ 9433 - d := by linarith
      nlinarith [mul_nonneg h0 h2]
    · have h2 : (0 : ℤ) ≤ d - 9434 := by linarith
      nlinarith [mul_nonneg h2 h2, h2]

def checkSmallRange : Bool :=
  (List.range 45).all fun m0 =>
    let m : ℤ := ↑(m0 + 1)
    (List.range 4492).all fun d0 =>
      let d : ℤ := ↑(d0 + 1)
      let disc := Delta m d
      if disc < 0 then true
      else
        let s : ℤ := ↑(Nat.sqrt disc.toNat)
        if s * s ≠ disc then true
        else
          let num1 := 3 * d ^ 2 + 2 * d + s
          let num2 := 3 * d ^ 2 + 2 * d - s
          let ok1 := if num1 % (2 * m) == 0 then
            let r := num1 / (2 * m)
            let p := r - d
            !(0 < p && d ^ 2 < 15 * p && Nat.Prime r.toNat && Nat.Prime p.toNat)
          else true
          let ok2 := if num2 % (2 * m) == 0 then
            let r := num2 / (2 * m)
            let p := r - d
            !(0 < p && d ^ 2 < 15 * p && Nat.Prime r.toNat && Nat.Prime p.toNat)
          else true
          ok1 && ok2

set_option maxHeartbeats 4000000 in
theorem regime2_narrow_hensel_strip_empty (p r : ℤ)
    (hp : Nat.Prime p.toNat) (hr : Nat.Prime r.toNat)
    (h_lower : p < r) (h_strip : (r - p) ^ 2 < 15 * p)
    (h_div : r ^ 2 ∣ L p) : False := by
  have hp_pos : 2 ≤ p := by have := hp.two_le; omega
  have hr_pos : 3 ≤ r := by linarith
  set d : ℤ := r - p
  have hd_pos : 1 ≤ d := by linarith
  have hd_sq : d ^ 2 < 15 * r := by nlinarith
  have h_expand : L p = r ^ 3 - (3 * d + 1) * r ^ 2 + ((3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12)) := by
    dsimp [L, d]; ring
  obtain ⟨k, hk⟩ := h_div
  set m : ℤ := k - r + (3 * d + 1)
  have hm_eq : m * r ^ 2 = (3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12) := by
    dsimp [m]; linarith
  have hm_ge1 : 1 ≤ m := by
    by_contra hlt
    have hm_le0 : m ≤ 0 := by linarith
    have h_lhs : m * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm_le0 (sq_nonneg r)
    have h_rhs : 0 < (3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12) := by
      by_cases hd6 : 6 ≤ d
      · nlinarith
      · interval_cases d <;> nlinarith
    linarith
  have hm_le45 : m ≤ 45 := by
    by_contra hgt
    have hm_ge46 : 46 ≤ m := by linarith
    have h_lhs : 46 * r ^ 2 ≤ m * r ^ 2 := by nlinarith
    have h_rhs : (3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12) < 46 * r ^ 2 := by nlinarith
    linarith
  set s : ℤ := 2 * m * r - (3 * d ^ 2 + 2 * d)
  have hs_sq : s ^ 2 = Delta m d := by
    dsimp [s, Delta]; linear_combination 4 * m * hm_eq
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hm_eq
    nlinarith [sq_nonneg (r - 3), mul_le_mul_of_nonneg_right hm_ge1 (sq_nonneg r)]
  have hsr : s * r = (3 * d ^ 2 + 2 * d) * r - 2 * (d ^ 3 + d ^ 2 + 12) := by
    dsimp [s]; linear_combination 2 * hm_eq
  have hs_nonneg : 0 ≤ s := by
    by_contra hneg
    push_neg at hneg
    have hrd : d + 2 ≤ r := by omega
    have hA0 : 0 ≤ 3 * d ^ 2 + 2 * d := by nlinarith
    have h2 : (3 * d ^ 2 + 2 * d) * (d + 2) ≤ (3 * d ^ 2 + 2 * d) * r :=
      mul_le_mul_of_nonneg_left hrd hA0
    have h3 : s * r < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ d - 2) (by nlinarith : (0 : ℤ) ≤ d ^ 2), sq_nonneg (d - 2)]
  by_cases hd_large : 4493 ≤ d
  · obtain ⟨h_low, h_high, h_neq⟩ := delta9_not_sq_large m d hm_ge1 hm_le45 hd_large
    have hQ_nonneg : 0 ≤ Q m d := by
      dsimp only [Q]
      have ht : -18000 ≤ (36 - 36 * m) - (6 - 2 * m) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hm_ge1) (sub_nonneg.2 hm_le45)]
      have hc : -1000 ≤ ((36 - 36 * m) - (6 - 2 * m) ^ 2) / 18 := by
        generalize (36 - 36 * m) - (6 - 2 * m) ^ 2 = X at ht ⊢
        omega
      have hd0 : (0 : ℤ) ≤ d := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hm_le45 hd0, mul_le_mul_of_nonneg_right hd_large hd0]
    have h9s : (3 * s) ^ 2 = Delta9 m d := by dsimp [Delta9]; linarith
    have h_lt1 : Q m d - 1 < 3 * s := by nlinarith
    have h_lt2 : 3 * s < Q m d + 1 := by nlinarith
    have h_eq : 3 * s = Q m d := by linarith
    exact h_neq (by rw [← h9s, h_eq])
  · have hd_le : d ≤ 4492 := by linarith
    have hpd : r - d = p := by dsimp [d]; ring
    have hstrip' : d ^ 2 < 15 * (r - d) := by rw [hpd]; exact h_strip
    have hm_le44 : m ≤ 44 := by
      by_contra h
      push_neg at h
      have h1 : 45 * r ^ 2 ≤ m * r ^ 2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg r)
      have hA : 3 * d ^ 2 + 2 * d < 45 * r := by nlinarith
      have hrpos : (0 : ℤ) < r := by omega
      have h2 : (3 * d ^ 2 + 2 * d) * r < 45 * r * r := mul_lt_mul_of_pos_right hA hrpos
      have hd3 : (0 : ℤ) < d ^ 3 := pow_pos (by omega) 3
      nlinarith [sq_nonneg d]
    have h_num1 : 3 * d ^ 2 + 2 * d + s = 2 * m * r := by dsimp [s]; ring
    have hc := Conjecture3.Regime2.allPairs m d hm_ge1 hm_le44 hd_pos hd_le
    rcases Conjecture3.Regime2.checkPair_sound m d s r hm_ge1 hs_sq h_num1 hc
        (by rw [hpd]; omega) hstrip' with h6 | h49
    · have h6' : r.toNat = 6 := by rw [h6]; rfl
      rw [h6'] at hr
      norm_num at hr
    · have h49' : r.toNat = 49 := by rw [h49]; rfl
      rw [h49'] at hr
      norm_num at hr

/-- A root candidate of Ben's checker that passes all four tests gives a counterexample to the
main theorem (helper for `checkSmallRange_true`). -/
theorem checkSmallRange_root_excluded (m d S num : ℤ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hS : S * S = Delta m d)
    (hnum : num = 3 * d ^ 2 + 2 * d + S ∨ num = 3 * d ^ 2 + 2 * d - S)
    (hmod : num % (2 * m) = 0) :
    ¬ (0 < num / (2 * m) - d ∧ d ^ 2 < 15 * (num / (2 * m) - d) ∧
        Nat.Prime (num / (2 * m)).toNat ∧ Nat.Prime (num / (2 * m) - d).toNat) := by
  rintro ⟨h0, h1, h2, h3⟩
  obtain ⟨r, hr⟩ : ∃ r, r = num / (2 * m) := ⟨_, rfl⟩
  rw [← hr] at h0 h1 h2 h3
  have hnr : num = 2 * m * r := by
    have := Int.emod_add_ediv num (2 * m)
    rw [hmod, ← hr] at this
    linarith
  have hs : (2 * m * r - (3 * d ^ 2 + 2 * d)) ^ 2 = Delta m d := by
    rcases hnum with h | h
    · have e : 2 * m * r - (3 * d ^ 2 + 2 * d) = S := by linarith
      rw [e, ← hS]; ring
    · have e : 2 * m * r - (3 * d ^ 2 + 2 * d) = -S := by linarith
      rw [e, ← hS]; ring
  have hkey : 4 * m * (m * r ^ 2 - ((3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12))) = 0 := by
    unfold Delta at hs
    linear_combination hs
  have hm_eq : m * r ^ 2 = (3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12) := by
    have h4m : 4 * m ≠ 0 := by omega
    have := (mul_eq_zero.mp hkey).resolve_left h4m
    linarith
  apply regime2_narrow_hensel_strip_empty (r - d) r h3 h2 (by omega)
    (by rw [show r - (r - d) = d by ring]; exact h1)
  refine ⟨r - 3 * d - 1 + m, ?_⟩
  unfold L
  linear_combination (-1 : ℤ) * hm_eq

/-- Ben's statement, with Ben's definition of `checkSmallRange`, proved as a corollary of the main
theorem (not by `decide`). -/
lemma checkSmallRange_true : checkSmallRange = true := by
  simp only [checkSmallRange, List.all_eq_true, List.mem_range]
  intro m0 hm0 d0 hd0
  generalize hmdef : ((m0 + 1 : ℕ) : ℤ) = m
  generalize hddef : ((d0 + 1 : ℕ) : ℤ) = d
  have hm1 : 1 ≤ m := by omega
  have hd1 : 1 ≤ d := by omega
  split
  · rfl
  · split
    · rfl
    · rename_i hsq
      have hS := not_not.mp hsq
      rw [Bool.and_eq_true]
      constructor
      · split
        · rename_i hmod
          have hx := checkSmallRange_root_excluded m d _ _ hm1 hd1 hS (Or.inl rfl)
            (beq_iff_eq.mp hmod)
          simp
          by_contra hc
          push_neg at hc
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
          exact hx ⟨sub_pos.mpr h1, h2, h3, h4⟩
        · rfl
      · split
        · rename_i hmod
          have hx := checkSmallRange_root_excluded m d _ _ hm1 hd1 hS (Or.inr rfl)
            (beq_iff_eq.mp hmod)
          simp
          by_contra hc
          push_neg at hc
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
          exact hx ⟨sub_pos.mpr h1, h2, h3, h4⟩
        · rfl

end Conjecture3.BenT825uFix
