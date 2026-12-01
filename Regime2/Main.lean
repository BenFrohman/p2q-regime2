/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.Certs1
import Regime2.Certs2
import Regime2.Certs3
import Regime2.Certs4

/-!
# Regime 2: the narrow Hensel strip is empty

Proof outline (Ben's): with `d := r - p`, `r^2 ∣ L p` gives `m r^2 = (3d^2+2d) r - (d^3+d^2+12)`;
`1 ≤ m ≤ 44`; `s := 2 m r - (3d^2+2d)` satisfies `h_num1 : 3*d^2+2*d+s = 2*m*r` and
`s^2 = Delta m d`. For `d ≥ 4493` the Runge squeeze `delta9_not_sq_large` is contradictory;
for `d ≤ 4492` the kernel-checked certificates leave only `r ∈ {6, 49}`, both composite.
-/

namespace Conjecture3.Regime2

theorem allPairs (m d : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 44) (h1 : 1 ≤ d) (h2 : d ≤ 4492) :
    checkPair m d = true := by
  interval_cases m
  exacts [pairs_1 d h1 h2, pairs_2 d h1 h2, pairs_3 d h1 h2, pairs_4 d h1 h2, pairs_5 d h1 h2, pairs_6 d h1 h2, pairs_7 d h1 h2, pairs_8 d h1 h2, pairs_9 d h1 h2, pairs_10 d h1 h2, pairs_11 d h1 h2, pairs_12 d h1 h2, pairs_13 d h1 h2, pairs_14 d h1 h2, pairs_15 d h1 h2, pairs_16 d h1 h2, pairs_17 d h1 h2, pairs_18 d h1 h2, pairs_19 d h1 h2, pairs_20 d h1 h2, pairs_21 d h1 h2, pairs_22 d h1 h2, pairs_23 d h1 h2, pairs_24 d h1 h2, pairs_25 d h1 h2, pairs_26 d h1 h2, pairs_27 d h1 h2, pairs_28 d h1 h2, pairs_29 d h1 h2, pairs_30 d h1 h2, pairs_31 d h1 h2, pairs_32 d h1 h2, pairs_33 d h1 h2, pairs_34 d h1 h2, pairs_35 d h1 h2, pairs_36 d h1 h2, pairs_37 d h1 h2, pairs_38 d h1 h2, pairs_39 d h1 h2, pairs_40 d h1 h2, pairs_41 d h1 h2, pairs_42 d h1 h2, pairs_43 d h1 h2, pairs_44 d h1 h2]

/-- Step 3: Complete Unconditional Closure of Regime 2. (Statement verbatim from Ben.) -/
theorem regime2_narrow_hensel_strip_empty (p r : ℤ)
    (hp : Nat.Prime p.toNat) (hr : Nat.Prime r.toNat)
    (h_lower : p < r) (h_strip : (r - p) ^ 2 < 15 * p)
    (h_div : r ^ 2 ∣ L p) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, p = r - d := ⟨r - p, by ring⟩
  have hsd : r - (r - d) = d := by ring
  rw [hsd] at h_strip
  have hp2 : 2 ≤ r - d := by
    have := hp.two_le
    omega
  have hd1 : 1 ≤ d := by omega
  have hr_pos : 0 < r := by omega
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hd3 : 1 ≤ d ^ 3 := by nlinarith
  obtain ⟨k, hk⟩ := h_div
  have hL : L (r - d) = r ^ 3 - (3 * d + 1) * r ^ 2 + (3 * d ^ 2 + 2 * d) * r
      - (d ^ 3 + d ^ 2 + 12) := by
    unfold L
    ring
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = k - r + 3 * d + 1 := ⟨_, rfl⟩
  have hmr : m * r ^ 2 = (3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12) := by
    rw [hm_def]
    linear_combination hL - hk
  -- m bounds
  have hA0 : 0 ≤ 3 * d ^ 2 + 2 * d := by nlinarith
  have hm1 : 1 ≤ m := by
    have hrd : d + 2 ≤ r := by omega
    have h2 : (3 * d ^ 2 + 2 * d) * (d + 2) ≤ (3 * d ^ 2 + 2 * d) * r :=
      mul_le_mul_of_nonneg_left hrd hA0
    by_contra h
    push_neg at h
    have h1 : m * r ^ 2 ≤ 0 * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by omega) (sq_nonneg r)
    nlinarith
  have hm44 : m ≤ 44 := by
    by_contra h
    push_neg at h
    have h1 : 45 * r ^ 2 ≤ m * r ^ 2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg r)
    have hA : 3 * d ^ 2 + 2 * d < 45 * r := by nlinarith
    have h2 : (3 * d ^ 2 + 2 * d) * r < 45 * r * r := mul_lt_mul_of_pos_right hA hr_pos
    nlinarith
  -- s and Ben's identity h_num1
  obtain ⟨s, hs_def⟩ : ∃ s : ℤ, s = 2 * m * r - (3 * d ^ 2 + 2 * d) := ⟨_, rfl⟩
  have h_num1 : 3 * d ^ 2 + 2 * d + s = 2 * m * r := by
    rw [hs_def]
    ring
  have hs_sq : s ^ 2 = Delta m d := by
    unfold Delta
    rw [hs_def]
    linear_combination (4 * m) * hmr
  rcases le_or_lt 4493 d with hbig | hsmall
  · -- Runge squeeze
    obtain ⟨h1, h2, h3⟩ := delta9_not_sq_large m d hm1 (by omega) hbig
    have hD : Delta9 m d = (3 * |s|) ^ 2 := by
      unfold Delta9
      rw [mul_pow, sq_abs, ← hs_sq]
      ring
    exact squeeze (Q m d) (3 * |s|) (Delta9 m d) (by positivity) (Q_nonneg m d hm1 hm44 hbig)
      h1 h2 hD h3
  · -- finite range: kernel certificates
    have hc := allPairs m d hm1 hm44 hd1 (by omega)
    rcases checkPair_sound m d s r hm1 hs_sq h_num1 hc (by omega) h_strip with h6 | h49
    · subst h6
      first
      | exact absurd hr (by norm_num)
      | exact absurd hr (by decide)
      | (rw [show Int.toNat 6 = 6 from rfl] at hr; norm_num at hr)
    · subst h49
      first
      | exact absurd hr (by norm_num)
      | exact absurd hr (by decide)
      | (rw [show Int.toNat 49 = 49 from rfl] at hr; norm_num at hr)

end Conjecture3.Regime2
