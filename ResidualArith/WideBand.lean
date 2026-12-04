/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import ResidualArith.HenselNarrow

/-!
# ResidualArith.WideBand: a uniform Runge squeeze for the R2 strip

Put `d = r - p`. Since `L(r - d) = r²(r - 3d - 1) + ((3d² + 2d) r - (d³ + d² + 12))`,
`r² ∣ L(p)` gives an integer `m` with `m r² = (3d² + 2d) r - (d³ + d² + 12)`, and
`y = 2 m r - (3d² + 2d)` satisfies `y² = Δ_m(d) = (3d² + 2d)² - 4 m (d³ + d² + 12)`.

The narrow-strip squeeze treats each `m ≤ 44` separately. Here the squeeze is uniform in `m`:
with `B = 81d² + 9(6 - 2m)d - 2m² - 6m` and `E = 72m(m² - 9)d + 4m²(m + 3)² + 34992m`,
the polynomial identity `(27 y)² = B² - E` holds (`runge_identity`). For `m ≥ 3` one has
`0 < E < 2B - 1` once `2m³ < d`, so `27|y|` lies strictly between `B - 1` and `B`; for
`m ∈ {1, 2}` one has `-(2B + 1) < E < 0` once `d ≥ 578`, so `27|y|` lies strictly between
`B` and `B + 1`. Either way `27 y` is not an integer, a contradiction.

`wide_band_strip_empty`: no integers `p, r` with `10⁶ < r`, `0 < p < r`,
`2 (3d² + 2d)³ ≤ d r³` (where `d = r - p`) and `r² ∣ L(p)`. No primality is needed.
The band hypothesis is roughly `r - p ≤ r^{3/5} / 2.2`. It is **assumed**, not derived from the
jump equations.

**Scope (honest).** For `r < 2.2 · 10⁹` the band lies inside the narrow strip `(r - p)² < 15 p`,
so it adds nothing there. For larger `r` it removes the part of the wide strip with
`15 p ≤ (r - p)² ` and `2 (3d² + 2d)³ ≤ d r³` (an infinite family, but a thin one).
Wide R2 in general (primes `p < r < p^{3/2}`, `r² ∣ L(p)`, `(r - p)² ≥ 15 p`) is **not** closed
here and remains open for the primes not covered by the existing certificates.
-/

namespace ResidualArith

/-- No integer square strictly between consecutive squares. -/
theorem wb_no_sq_between {a z : ℤ} (ha : 0 ≤ a) (h1 : a ^ 2 < z ^ 2) (h2 : z ^ 2 < (a + 1) ^ 2) :
    False := by
  have k1 : |a| < |z| := sq_lt_sq.mp h1
  have k2 : |z| < |a + 1| := sq_lt_sq.mp h2
  rw [abs_of_nonneg ha] at k1
  rw [abs_of_nonneg (show (0 : ℤ) ≤ a + 1 by linarith)] at k2
  linarith [Int.add_one_le_of_lt k1]

/-- The uniform Runge identity `(27 y)² = B² - E`. -/
theorem runge_identity (m d y : ℤ)
    (hy : y ^ 2 = (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12)) :
    (27 * y) ^ 2 = (81 * d ^ 2 + 9 * (6 - 2 * m) * d - 2 * m ^ 2 - 6 * m) ^ 2 -
      (72 * m * (m ^ 2 - 9) * d + 4 * m ^ 2 * (m + 3) ^ 2 + 34992 * m) := by
  rw [mul_pow, hy]; ring

/-- Uniform squeeze for `m ≥ 3`: if `2 m³ < d`, then `Δ_m(d)` is not a square. -/
theorem squeeze_large_m (m d y : ℤ) (hm : 3 ≤ m) (hd : 2 * m ^ 3 < d)
    (hy : y ^ 2 = (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12)) : False := by
  have h27 := runge_identity m d y hy
  have hm0 : 0 < m := by linarith
  have hm3pos : 0 < m ^ 3 := by positivity
  have hd0 : 0 < d := by linarith
  have hm2 : 9 ≤ m ^ 2 := by nlinarith
  have hcube : m ^ 3 = m * m ^ 2 := by ring
  have hm9 : 9 * m ≤ m ^ 3 := by
    rw [hcube]; nlinarith [mul_le_mul_of_nonneg_left hm2 hm0.le]
  have h18 : 18 * m < d := by linarith
  have hE0 : 0 ≤ 72 * m * (m ^ 2 - 9) * d :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hd0.le
  have hEpos : 0 < 72 * m * (m ^ 2 - 9) * d + 4 * m ^ 2 * (m + 3) ^ 2 + 34992 * m := by
    have : 0 ≤ 4 * m ^ 2 * (m + 3) ^ 2 := by positivity
    linarith
  have h1 : 2 * m ^ 3 * d < d * d := mul_lt_mul_of_pos_right hd hd0
  have h3 : (m + 3) ^ 2 ≤ 4 * m ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (by linarith : (0 : ℤ) ≤ m + 1)]
  have h4 : m ^ 2 * (m + 3) ^ 2 ≤ m ^ 2 * (4 * m ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg m)
  have h5 : m * (2 * m ^ 3) < m * d := mul_lt_mul_of_pos_left hd hm0
  have h6 : 18 * m * d < d * d := mul_lt_mul_of_pos_right h18 hd0
  have h7 : 18 * m * (18 * m) < d * d := mul_lt_mul'' h18 h18 (by linarith) (by linarith)
  have h9 : m ≤ m * m := by nlinarith
  have h8 : 1 ≤ d * d := by nlinarith
  have hmd : 0 ≤ m * d := (mul_pos hm0 hd0).le
  have hlt : 72 * m * (m ^ 2 - 9) * d + 4 * m ^ 2 * (m + 3) ^ 2 + 34992 * m <
      2 * (81 * d ^ 2 + 9 * (6 - 2 * m) * d - 2 * m ^ 2 - 6 * m) - 1 := by
    nlinarith
  have hB : 0 ≤ 81 * d ^ 2 + 9 * (6 - 2 * m) * d - 2 * m ^ 2 - 6 * m - 1 := by
    nlinarith
  refine wb_no_sq_between (a := 81 * d ^ 2 + 9 * (6 - 2 * m) * d - 2 * m ^ 2 - 6 * m - 1)
    (z := 27 * y) hB ?_ ?_
  · rw [h27]; nlinarith
  · rw [h27]; nlinarith

/-- Squeeze for `m ∈ {1, 2}`: if `578 ≤ d`, then `Δ_m(d)` is not a square. -/
theorem squeeze_small_m (m d y : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (hd : 578 ≤ d)
    (hy : y ^ 2 = (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12)) : False := by
  have h27 := runge_identity m d y hy
  have hdd : 578 * d ≤ d * d := mul_le_mul_of_nonneg_right hd (by linarith)
  interval_cases m
  · refine wb_no_sq_between (a := 81 * d ^ 2 + 9 * (6 - 2 * 1) * d - 2 * 1 ^ 2 - 6 * 1)
      (z := 27 * y) (by nlinarith) ?_ ?_
    · rw [h27]; nlinarith
    · rw [h27]; nlinarith
  · refine wb_no_sq_between (a := 81 * d ^ 2 + 9 * (6 - 2 * 2) * d - 2 * 2 ^ 2 - 6 * 2)
      (z := 27 * y) (by nlinarith) ?_ ?_
    · rw [h27]; nlinarith
    · rw [h27]; nlinarith

/-- **Runge band of the R2 strip.** No integers `p, r` with `10⁶ < r`, `0 < p < r`,
`2 (3d² + 2d)³ ≤ d r³` for `d = r - p`, and `r² ∣ L(p)`. The band bound is the hypothesis
`hband`; it is assumed, not derived. Wide R2 in general remains open. -/
theorem wide_band_strip_empty (p r : ℤ) (hr : 10 ^ 6 < r) (hp : 0 < p) (hpr : p < r)
    (hband : 2 * (3 * (r - p) ^ 2 + 2 * (r - p)) ^ 3 ≤ (r - p) * r ^ 3)
    (hdiv : r ^ 2 ∣ L p) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, p = r - d := ⟨r - p, by ring⟩
  have e : r - (r - d) = d := by ring
  rw [e] at hband
  have hd0 : 0 < d := by linarith
  have hdr : d < r := by linarith
  have hr0 : 0 < r := by linarith
  have hL : L (r - d) = r ^ 2 * (r - 3 * d - 1) +
      ((3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12)) := by
    unfold L; ring
  obtain ⟨m, hm⟩ : r ^ 2 ∣ (3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12) := by
    have := dvd_sub hdiv (dvd_mul_right (r ^ 2) (r - 3 * d - 1))
    rw [hL] at this
    simpa using this
  have hC : 0 < d ^ 3 + d ^ 2 + 12 := by positivity
  have hcpos : 0 < 3 * d ^ 2 + 2 * d := by positivity
  -- `m r < 3d² + 2d`
  have hmr : m * r < 3 * d ^ 2 + 2 * d := by
    by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_left h hr0.le
    nlinarith
  -- `1 ≤ m`
  have hm1 : 1 ≤ m := by
    by_contra h
    push_neg at h
    have hnp : r ^ 2 * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (by linarith)
    have a1 := mul_lt_mul_of_pos_left hdr (by positivity : (0 : ℤ) < 3 * d ^ 2)
    have a2 := mul_lt_mul_of_pos_left hr (by positivity : (0 : ℤ) < 2 * d)
    have a3 : d ^ 2 ≤ d ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg d) (by linarith : (0 : ℤ) ≤ d - 1)]
    nlinarith
  have hy : (2 * m * r - (3 * d ^ 2 + 2 * d)) ^ 2 =
      (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12) := by
    linear_combination (-4 * m) * hm
  have hbig : m * 10 ^ 6 < 3 * d ^ 2 + 2 * d := by
    have := mul_lt_mul_of_pos_left hr (by linarith : (0 : ℤ) < m)
    linarith
  have hd578 : 578 ≤ d := by
    by_contra h
    push_neg at h
    have hle : d ≤ 577 := by omega
    have : d * d ≤ 577 * 577 := mul_le_mul hle hle hd0.le (by norm_num)
    nlinarith
  rcases le_or_gt m 2 with hm2 | hm3
  · exact squeeze_small_m m d _ hm1 hm2 hd578 hy
  · have hmr0 : 0 ≤ m * r := (mul_pos (by linarith) hr0).le
    have h1 : (m * r) ^ 3 < (3 * d ^ 2 + 2 * d) ^ 3 := pow_lt_pow_left₀ hmr hmr0 (by norm_num)
    rw [mul_pow] at h1
    have h2 : (2 * m ^ 3) * r ^ 3 < d * r ^ 3 := by linarith
    have hm3' : 2 * m ^ 3 < d := lt_of_mul_lt_mul_right h2 (pow_nonneg hr0.le 3)
    exact squeeze_large_m m d _ (by omega) hm3' hy

/-- Natural-number form of `wide_band_strip_empty`. -/
theorem wide_band_strip_empty_nat {p r : ℕ} (hr : 10 ^ 6 < r) (hp : 0 < p) (hpr : p < r)
    (hband : 2 * (3 * (r - p) ^ 2 + 2 * (r - p)) ^ 3 ≤ (r - p) * r ^ 3) :
    ¬ ((r : ℤ) ^ 2 ∣ L p) := by
  intro h
  refine wide_band_strip_empty p r (by exact_mod_cast hr) (by exact_mod_cast hp)
    (by exact_mod_cast hpr) ?_ h
  have e : ((r - p : ℕ) : ℤ) = (r : ℤ) - p := by push_cast [hpr.le]; ring
  rw [← e]
  exact_mod_cast hband

end ResidualArith
