/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Tactic

/-!
# ResidualArith.HenselNarrow: discriminant of `L(x) = x³ - x² - 12` and Hensel lifting

* `disc_L`: the discriminant of `x³ + b x² + c x + d` at `(b, c, d) = (-1, 0, -12)` is
  `-3936 = -2⁵ · 3 · 41`.
* `bezout_L`: `(6x - 328) L(x) + (-2x² + 110x - 36) L'(x) = 3936`. Hence a prime `r` with
  `r ∣ L(a)` and `r ∣ L'(a)` (a repeated root mod `r`) divides `3936`: only `r ∈ {2, 3, 41}`.
* `L_taylor`: `L(a + h) = L(a) + L'(a) h + (3a - 1) h² + h³`.
* Hensel uniqueness (`hensel_unique`): for a prime `r` and a simple root `a` mod `r`
  (`r ∤ L'(a)`), two solutions `x ≡ y ≡ a (mod r)` of `r² ∣ L(·)` agree mod `r²`. And
  existence (`hensel_exists`): a simple root lifts to a solution mod `r²`.
  So for `r ∤ 3936`, `r² ∣ L(p)` forces `p` into the (unique) lift of a root mod `r`.
* `r = 41`: mod `41` the cubic is `(x - 28)² (x - 27)`; the double root `28` has no lift mod
  `41²`, and the simple root `27` lifts to `1257` mod `1681`. Kernel-checked
  (`decide` on all residues): `41² ∣ L(p) ↔ p ≡ 1257 (mod 1681)`. Hence no `p < 41`
  (so none in the narrow strip `p < 41 < p^{3/2}`) has `41² ∣ L(p)`.

**Not proved here.** The computation "no primes `5 ≤ p < r ≤ 10⁶` with `r² ∣ L(p)`" is already
the kernel theorem `hensel_r_le_1e6` of `BenFrohman/p2q-jumps-lean`
(`P2qJumps/Hensel.lean`); it is not re-proved or claimed here. This file does not close
Hypothesis R2 (wide strip, `r > 10⁶`). The residual remains open.
-/

namespace ResidualArith

/-- `L(x) = x³ - x² - 12`. -/
def L (x : ℤ) : ℤ := x ^ 3 - x ^ 2 - 12

/-- `L'(x) = 3x² - 2x`. -/
def L' (x : ℤ) : ℤ := 3 * x ^ 2 - 2 * x

/-- Discriminant of the monic cubic `x³ + b x² + c x + d`. -/
def discCubic (b c d : ℤ) : ℤ := b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d

/-- `Δ(L) = -3936`. -/
theorem disc_L : discCubic (-1) 0 (-12) = -3936 := by unfold discCubic; norm_num

/-- `3936 = 2⁵ · 3 · 41`. -/
theorem factor_3936 : (3936 : ℤ) = 2 ^ 5 * 3 * 41 := by norm_num

/-- Bézout identity witnessing `Δ(L)` as a resultant: `u L + v L' = 3936`. -/
theorem bezout_L (x : ℤ) : (6 * x - 328) * L x + (-2 * x ^ 2 + 110 * x - 36) * L' x = 3936 := by
  unfold L L'; ring

/-- A repeated root mod a prime `r` forces `r ∣ 3936`. -/
theorem repeated_root_dvd {r : ℕ} {a : ℤ} (h1 : (r : ℤ) ∣ L a) (h2 : (r : ℤ) ∣ L' a) :
    (r : ℤ) ∣ 3936 := by
  have := bezout_L a
  rw [← this]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

/-- A prime `r` dividing `3936` is `2`, `3` or `41`. -/
theorem prime_dvd_3936 {r : ℕ} (hr : r.Prime) (h : (r : ℤ) ∣ 3936) : r = 2 ∨ r = 3 ∨ r = 41 := by
  have h' : r ∣ 3936 := by exact_mod_cast h
  have : r ∣ 2 ^ 5 * 3 * 41 := by simpa using h'
  rcases (Nat.Prime.dvd_mul hr).1 this with h1 | h1
  · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h2)
      exact Or.inl this
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h2))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h1))

/-- Roots mod a prime `r ∉ {2, 3, 41}` are simple. -/
theorem root_simple {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3) (h41 : r ≠ 41) {a : ℤ}
    (h : (r : ℤ) ∣ L a) : ¬ (r : ℤ) ∣ L' a := fun hd => by
  rcases prime_dvd_3936 hr (repeated_root_dvd h hd) with e | e | e <;> contradiction

/-- Taylor expansion. -/
theorem L_taylor (a h : ℤ) : L (a + h) = L a + L' a * h + (3 * a - 1) * h ^ 2 + h ^ 3 := by
  unfold L L'; ring

/-- Factorisation of the difference. -/
theorem L_sub (x y : ℤ) : L x - L y = (x - y) * (x ^ 2 + x * y + y ^ 2 - x - y) := by
  unfold L; ring

/-- **Hensel uniqueness for a simple root.** -/
theorem hensel_unique {r : ℕ} (hr : r.Prime) {a x y : ℤ} (hs : ¬ (r : ℤ) ∣ L' a)
    (hx : (r : ℤ) ∣ x - a) (hy : (r : ℤ) ∣ y - a)
    (Lx : (r : ℤ) ^ 2 ∣ L x) (Ly : (r : ℤ) ^ 2 ∣ L y) : (r : ℤ) ^ 2 ∣ x - y := by
  have hrp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  have hxe : x = a + r * u := by linarith
  have hye : y = a + r * v := by linarith
  have hdiff : (r : ℤ) ^ 2 ∣ L x - L y := dvd_sub Lx Ly
  rw [L_sub] at hdiff
  have hxy : x - y = r * (u - v) := by rw [hxe, hye]; ring
  have hc : x ^ 2 + x * y + y ^ 2 - x - y
      = L' a + r * ((3 * a - 1) * (u + v) + r * (u ^ 2 + u * v + v ^ 2)) := by
    rw [hxe, hye]; unfold L'; ring
  rw [hxy, hc] at hdiff
  have h2 : (r : ℤ) ∣ (u - v) * (L' a + r * ((3 * a - 1) * (u + v) + r * (u ^ 2 + u * v + v ^ 2))) := by
    have : (r : ℤ) * r ∣ r * ((u - v) * (L' a + r * ((3 * a - 1) * (u + v) + r * (u ^ 2 + u * v + v ^ 2)))) := by
      have e : (r : ℤ) ^ 2 = r * r := by ring
      rw [e] at hdiff
      calc (r : ℤ) * r ∣ r * (u - v) * (L' a + r * ((3 * a - 1) * (u + v) + r * (u ^ 2 + u * v + v ^ 2))) := hdiff
        _ = _ := by ring
    exact (mul_dvd_mul_iff_left hrp.ne_zero).1 this
  have h3 : (r : ℤ) ∣ (u - v) * L' a := by
    have e : (u - v) * (L' a + r * ((3 * a - 1) * (u + v) + r * (u ^ 2 + u * v + v ^ 2)))
        = (u - v) * L' a + r * ((u - v) * ((3 * a - 1) * (u + v) + r * (u ^ 2 + u * v + v ^ 2))) := by ring
    rw [e] at h2
    exact (dvd_add_left (dvd_mul_right (r : ℤ) _)).1 h2
  have h4 : (r : ℤ) ∣ u - v := by
    rcases hrp.dvd_or_dvd h3 with h | h
    · exact h
    · exact absurd h hs
  obtain ⟨w, hw⟩ := h4
  exact ⟨w, by rw [hxy, hw]; ring⟩

/-- **Hensel existence for a simple root.** If `r ∣ L a` and `r ∤ L' a`, some lift
`a + r t` satisfies `r² ∣ L (a + r t)`. -/
theorem hensel_exists {r : ℕ} (hr : r.Prime) {a : ℤ} (hroot : (r : ℤ) ∣ L a)
    (hs : ¬ (r : ℤ) ∣ L' a) : ∃ t : ℤ, (r : ℤ) ^ 2 ∣ L (a + r * t) := by
  have hrp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hcop : IsCoprime (r : ℤ) (L' a) := (Prime.coprime_iff_not_dvd hrp).2 hs
  obtain ⟨m, hm⟩ := hroot
  obtain ⟨k, s, hks⟩ := hcop
  refine ⟨-m * s, m * k + (3 * a - 1) * (-m * s) ^ 2 + r * (-m * s) ^ 3, ?_⟩
  rw [L_taylor, hm]
  linear_combination (-(r : ℤ) * m) * hks

/-- Every solution of `p² ∣ L` mod a simple root is the Hensel lift: if `r ∤ 3936`,
`r² ∣ L x`, `r² ∣ L y`, and `x ≡ y (mod r)`, then `x ≡ y (mod r²)`. -/
theorem sq_root_determined_mod_r {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3) (h41 : r ≠ 41)
    {x y : ℤ} (hxy : (r : ℤ) ∣ x - y) (Lx : (r : ℤ) ^ 2 ∣ L x) (Ly : (r : ℤ) ^ 2 ∣ L y) :
    (r : ℤ) ^ 2 ∣ x - y := by
  have hrx : (r : ℤ) ∣ L x := dvd_trans (dvd_pow_self _ (by norm_num)) Lx
  have hs := root_simple hr h2 h3 h41 hrx
  have hy : (r : ℤ) ∣ y - x := by
    have : y - x = -(x - y) := by ring
    rw [this]; exact dvd_neg.2 hxy
  have hLx : ¬ (r : ℤ) ∣ L' x := hs
  exact hensel_unique hr hLx (by simp) hy Lx Ly

/-! ### The prime `r = 41` -/

/-- Kernel-decided: the residues `a < 1681` with `1681 ∣ L a` are exactly `1257`. -/
theorem L41_sq_residues : ∀ a : Fin 1681, (1681 : ℤ) ∣ L (a : ℤ) → (a : ℕ) = 1257 := by
  decide +kernel

/-- `41² ∣ L(p)` forces `p ≡ 1257 (mod 1681)`. -/
theorem L41_sq_dvd {p : ℤ} (h : (1681 : ℤ) ∣ L p) : p % 1681 = 1257 := by
  have hmod : p ≡ p % 1681 [ZMOD 1681] := (Int.mod_modEq p 1681).symm
  have hL : L p ≡ L (p % 1681) [ZMOD 1681] := by
    unfold L; exact ((hmod.pow 3).sub (hmod.pow 2)).sub_right 12
  have hd : (1681 : ℤ) ∣ L (p % 1681) :=
    Int.modEq_zero_iff_dvd.1 (hL.symm.trans (Int.modEq_zero_iff_dvd.2 h))
  have h0 : 0 ≤ p % 1681 := Int.emod_nonneg _ (by norm_num)
  have h1 : p % 1681 < 1681 := Int.emod_lt_of_pos _ (by norm_num)
  have key := L41_sq_residues ⟨(p % 1681).toNat, by omega⟩
    (by simpa [Int.toNat_of_nonneg h0] using hd)
  simp only at key
  omega

/-- Converse: `L 1257` is divisible by `41² = 1681`. -/
theorem L_1257 : (1681 : ℤ) ∣ L 1257 := by unfold L; norm_num

/-- `41² ∣ L(p) ↔ p ≡ 1257 (mod 1681)`. -/
theorem L41_sq_dvd_iff (p : ℤ) : (1681 : ℤ) ∣ L p ↔ p % 1681 = 1257 := by
  refine ⟨L41_sq_dvd, fun h => ?_⟩
  have hmod : p ≡ 1257 [ZMOD 1681] := by
    have : p % 1681 = 1257 % 1681 := by rw [h]; norm_num
    exact this
  have hL : L p ≡ L 1257 [ZMOD 1681] := by
    unfold L; exact ((hmod.pow 3).sub (hmod.pow 2)).sub_right 12
  exact Int.modEq_zero_iff_dvd.1 (hL.trans (Int.modEq_zero_iff_dvd.2 L_1257))

/-- Mod `41`: `L(x) = (x - 28)² (x - 27) + 41 (2x² - 56x + 516)`, so `28` is a double root
and `27` a simple root. -/
theorem L_mod41_factor (x : ℤ) :
    L x = (x - 28) ^ 2 * (x - 27) + 41 * (2 * x ^ 2 - 56 * x + 516) := by
  unfold L; ring

/-- Roots of `L` mod `41` are `27` and `28`. -/
theorem L_roots_mod41 : ∀ a : Fin 41, (41 : ℤ) ∣ L (a : ℤ) ↔ ((a : ℕ) = 27 ∨ (a : ℕ) = 28) := by
  decide +kernel

/-- The double root `28` does not lift to a root mod `41²`: no `p ≡ 28 (mod 41)` has
`41² ∣ L p`. -/
theorem double_root_28_no_lift {p : ℤ} (hp : p % 41 = 28) : ¬ (1681 : ℤ) ∣ L p := by
  intro h
  have := L41_sq_dvd h
  omega

/-- The simple root `27` lifts uniquely: `41² ∣ L p` with `p ≡ 27 (mod 41)` iff `p ≡ 1257 (mod 1681)`. -/
theorem simple_root_27_lift {p : ℤ} (hp : p % 41 = 27) :
    (1681 : ℤ) ∣ L p ↔ p % 1681 = 1257 := L41_sq_dvd_iff p

/-- No `p` with `0 ≤ p < 41` (in particular none in the narrow strip `p < 41 < p^{3/2}`)
has `41² ∣ L(p)`. -/
theorem no_p_below_41 {p : ℤ} (h0 : 0 ≤ p) (h1 : p < 41) : ¬ (1681 : ℤ) ∣ L p := by
  intro h
  have := L41_sq_dvd h
  omega

/-- The narrow strip at `r = 41`: `p < 41`, `41² < p³` (i.e. `41 < p^{3/2}`) and `41² ∣ L p`
is impossible. -/
theorem narrow_strip_r41_empty {p : ℤ} (hp0 : 0 ≤ p) (hpr : p < 41) (_hr : 41 ^ 2 < p ^ 3) :
    ¬ (41 : ℤ) ^ 2 ∣ L p := by
  have := no_p_below_41 hp0 hpr
  simpa using this

end ResidualArith
