/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib

/-!
FIXED variant of Ben's t825u source. Every deviation from the verbatim source
(`BenVerbatim/Regime2.lean`, byte-identical to Ben's paste) is listed in
`BEN_T825U_FIXES.diff`. The statement of `regime2_narrow_hensel_strip_empty` is unchanged;
here it is proved in `BenVerbatimFixed/Final.lean` from `..._of_check` plus the certificate
`checkSmallRange_true` (`BenVerbatimFixed/Check.lean`).
-/

namespace Conjecture3.Regime2.BenVerbatimFixed

def L (p : ℤ) : ℤ := p ^ 3 - p ^ 2 - 12

def Q (m d : ℤ) : ℤ :=
  9 * d ^ 2 + (6 - 2 * m) * d + ((36 - 36 * m) - (6 - 2 * m) ^ 2) / 18

def Delta (m d : ℤ) : ℤ :=
  (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12)

def Delta9 (m d : ℤ) : ℤ := 9 * Delta m d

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

theorem regime2_narrow_hensel_strip_empty_of_check (p r : ℤ)
    (hp : Nat.Prime p.toNat) (hr : Nat.Prime r.toNat)
    (h_lower : p < r) (h_strip : (r - p) ^ 2 < 15 * p)
    (h_div : r ^ 2 ∣ L p) (checkSmallRange_true : checkSmallRange = true) : False := by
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
      have ht : -18000 ≤ (36 - 36 * m) - (6 - 2 * m) ^ 2 := by nlinarith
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
    have h_check := checkSmallRange_true
    simp only [checkSmallRange, List.all_eq_true, List.mem_range] at h_check
    specialize h_check (m - 1).toNat (by omega) (d - 1).toNat (by omega)
    have hm_cast : (↑((m - 1).toNat + 1) : ℤ) = m := by omega
    have hd_cast : (↑((d - 1).toNat + 1) : ℤ) = d := by omega
    rw [hm_cast, hd_cast] at h_check
    have h_disc_nonneg : 0 ≤ Delta m d := by rw [← hs_sq]; exact sq_nonneg s
    have hσ : ((Delta m d).toNat.sqrt : ℤ) = s := by
      have hnat : (Delta m d).toNat = s.toNat ^ 2 := by
        have hz : ((Delta m d).toNat : ℤ) = ((s.toNat ^ 2 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg h_disc_nonneg]
          push_cast
          rw [Int.toNat_of_nonneg hs_nonneg, hs_sq]
        exact_mod_cast hz
      rw [hnat, Nat.sqrt_eq']
      exact Int.toNat_of_nonneg hs_nonneg
    rw [hσ] at h_check
    have h_num1 : 3 * d ^ 2 + 2 * d + s = 2 * m * r := by dsimp [s]; ring
    have hmod1 : ((3 * d ^ 2 + 2 * d + s) % (2 * m) == 0) = true := by
      rw [h_num1, Int.mul_emod_right]; rfl
    have hdiv1 : (3 * d ^ 2 + 2 * d + s) / (2 * m) = r := by
      rw [h_num1]; exact Int.mul_ediv_cancel_left r (by omega)
    have hp_eq : r - d = p := by dsimp [d]; ring
    have hpos : 0 < p := by omega
    split_ifs at h_check with h1 h2 h3 h4
    · omega
    · exact h2 (by rw [← hs_sq]; ring)
    · rw [hdiv1, hp_eq] at h_check
      simp [hpos, h_strip, hr, hp] at h_check
    · rw [hdiv1, hp_eq] at h_check
      simp [hpos, h_strip, hr, hp] at h_check
    · exact h3 hmod1
    · exact h3 hmod1

end Conjecture3.Regime2.BenVerbatimFixed
