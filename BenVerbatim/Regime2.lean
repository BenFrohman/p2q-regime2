/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib

/-!
Ben's t825u source, VERBATIM. The ONLY wrapper added around his 104 lines is this header,
`import Mathlib`, and the `namespace Conjecture3.Regime2.BenVerbatim` ... `end` pair.
The body (between the two marker comments) is byte-identical to
/workspace/regime2-v16/ben_t825u/body_verbatim.lean (sha256 318168418f78ccee2e519419b218b792a44834e9a34b179859d1429838735325).
-/

namespace Conjecture3.Regime2.BenVerbatim

def L (p : ℤ) : ℤ := p ^ 3 - p ^ 2 - 12

def Q (m d : ℤ) : ℤ :=
  9 * d ^ 2 + (6 - 2 * m) * d + ((36 - 36 * m) - (6 - 2 * m) ^ 2) / 18

def Delta (m d : ℤ) : ℤ :=
  (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12)

def Delta9 (m d : ℤ) : ℤ := 9 * Delta m d

lemma delta9_not_sq_large (m d : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 45) (hd : 4493 ≤ d) :
    (Q m d - 1) ^ 2 < Delta9 m d ∧ Delta9 m d < (Q m d + 1) ^ 2 ∧ Delta9 m d ≠ (Q m d) ^ 2 := by
  interval_cases m <;> dsimp [Q, Delta9, Delta] <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith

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

lemma checkSmallRange_true : checkSmallRange = true := by decide

theorem regime2_narrow_hensel_strip_empty (p r : ℤ)
    (hp : Nat.Prime p.toNat) (hr : Nat.Prime r.toNat)
    (h_lower : p < r) (h_strip : (r - p) ^ 2 < 15 * p)
    (h_div : r ^ 2 ∣ L p) : False := by
  have hp_pos : 2 ≤ p := by exact_mod_cast hp.two_le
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
    dsimp [s, Delta]; linear_combination -4 * m * hm_eq
  by_cases hd_large : 4493 ≤ d
  · obtain ⟨h_low, h_high, h_neq⟩ := delta9_not_sq_large m d hm_ge1 hm_le45 hd_large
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
    split_ifs at h_check with h1 h2
    · omega
    · exfalso; apply h2
      have h_sqrt : (Nat.sqrt (Delta m d).toNat) ^ 2 = (Delta m d).toNat := by
        rw [← Nat.isSquare_iff_isSqrt]
        refine ⟨s.natAbs, ?_⟩
        zify; rw [natAbs_sq, ← hs_sq, Int.toNat_of_nonneg h_disc_nonneg]
      zify at h_sqrt; rw [Int.toNat_of_nonneg h_disc_nonneg] at h_sqrt; linarith
    · have h_num1 : 3 * d ^ 2 + 2 * d + s = 2 * m * r := by dsimp [s]; ring
      simp only [h_num1, Int.mul_ediv_cancel_left _ (by omega : 2 * m ≠ 0),
        Int.mul_emod_right, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h_check
      have hp_eq : r - d = p := by dsimp [d]; ring
      rw [hp_eq] at h_check
      tauto

end Conjecture3.Regime2.BenVerbatim
