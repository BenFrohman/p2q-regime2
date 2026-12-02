/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# AbundancyCeiling: the abundancy ceiling and the totient floor (core Lean `Nat` only)

This file has no imports. Every statement is about core `Nat` arithmetic.

Setting (as in `PhiSigmaBox/Formalized.lean`): `p ≠ q` primes, `n = p²q`, `N = n + 12`, and the
jump equations `σ(N) = σ(n) + 12`, `φ(N) = φ(n) + 12`, with the closed forms
`σ(p²q) = (1 + p + p²)(1 + q)` (`sigmaForm p q`) and `φ(p²q) = p(p - 1)(q - 1)` (`phiForm p q`).
The box `(p, k)` (`BoxEmpty p k`) only allows `q ≥ 3p²`.

Under the jumps, `σ(N)/N = ((1 + p + p²)(1 + q) + 12) / (p²q + 12)`. These are the polynomials
of `sigmaForm` and `phiForm`, written out here because this file imports nothing.

* `abundancy_ceiling_sound`: for `p ≥ 3` and `q₀ ≤ q`, the ratio
  `((1 + p + p²)(1 + q) + 12) / (p²q + 12)` is at most its value at `q₀` (cross-multiplied).
  With `q₀ = 3p²` (`abundancy_ceiling_box`) this is the abundancy ceiling of the box.
* `numMax_seven`, `denMax_seven`: at `p = 7`, `q₀ = 3 · 7² = 147`, the ceiling is
  `8448 / 7215 = 2816 / 2405`, i.e. `numMax = 2816`, `denMax = 2405`.
* `h_ab_upper`: for `p = 7`, `q ≥ 147` and `s = (1 + 7 + 7²)(1 + q) + 12` (the value of `σ(N)`
  under the σ-jump), `2405 · s ≤ 2816 · (7²q + 12)`, i.e. `σ(N)/N ≤ 2816/2405`.
* `totient_floor_sound`: for `p ≥ 3` and `1 ≤ q₀ ≤ q`, the ratio
  `(p(p - 1)(q - 1) + 12) / (p²q + 12)` is at least its value at `q₀` (cross-multiplied).
* `h_phi_lower`: for `p = 7`, `q ≥ 147` and `t = 7 · 6 · (q - 1) + 12` (the value of `φ(N)` under
  the φ-jump), `2048 · (7²q + 12) ≤ 2405 · t`, i.e. `φ(N)/N ≥ 2048/2405`.

These are bounds only. Nothing here proves `BoxEmpty 7 6`, `BoxEmpty 7 7`, `BoxEmpty 7 8` or any
other box, and the residual remains open.
-/

namespace PhiSigmaBox

/-- Cross-multiplied antitonicity of `q ↦ (X q + Y) / (U q + V)` when `X V ≤ Y U`. -/
theorem cross_antitone {X Y U V q₀ q : Nat} (hXV : X * V ≤ Y * U) (hq : q₀ ≤ q) :
    (X * q + Y) * (U * q₀ + V) ≤ (X * q₀ + Y) * (U * q + V) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h := Nat.mul_le_mul_left d hXV
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] at h ⊢
  omega

/-- `12 (1 + p + p²) ≤ p² (1 + p + p² + 12)` for `p ≥ 3`. -/
theorem ceiling_coeff {p : Nat} (hp : 3 ≤ p) :
    (1 + p + p ^ 2) * 12 ≤ (1 + p + p ^ 2 + 12) * p ^ 2 := by
  have h1 : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp
  have h2 : 3 * (p * p) ≤ p * (p * p) := Nat.mul_le_mul_right (p * p) hp
  have h3 : 3 * (p * (p * p)) ≤ p * (p * (p * p)) := Nat.mul_le_mul_right (p * (p * p)) hp
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] at h1 h2 h3 ⊢
  omega

/-- **Abundancy ceiling.** For `p ≥ 3` and `q₀ ≤ q`:
`((1 + p + p²)(1 + q) + 12) · (p²q₀ + 12) ≤ ((1 + p + p²)(1 + q₀) + 12) · (p²q + 12)`,
i.e. `(σ(p²q) + 12) / (p²q + 12) ≤ (σ(p²q₀) + 12) / (p²q₀ + 12)` in the closed form. -/
theorem abundancy_ceiling_sound {p q₀ q : Nat} (hp : 3 ≤ p) (hq : q₀ ≤ q) :
    ((1 + p + p ^ 2) * (1 + q) + 12) * (p ^ 2 * q₀ + 12) ≤
      ((1 + p + p ^ 2) * (1 + q₀) + 12) * (p ^ 2 * q + 12) := by
  have key := cross_antitone (X := 1 + p + p ^ 2) (Y := 1 + p + p ^ 2 + 12) (U := p ^ 2)
    (V := 12) (ceiling_coeff hp) hq
  have e : ∀ r : Nat, (1 + p + p ^ 2) * (1 + r) + 12 = (1 + p + p ^ 2) * r + (1 + p + p ^ 2 + 12) :=
    fun r => by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [e q, e q₀]
  exact key

/-- The abundancy ceiling of the box `(p, k)`, which only allows `q ≥ 3p²`. -/
theorem abundancy_ceiling_box {p q : Nat} (hp : 3 ≤ p) (hq : 3 * p ^ 2 ≤ q) :
    ((1 + p + p ^ 2) * (1 + q) + 12) * (p ^ 2 * (3 * p ^ 2) + 12) ≤
      ((1 + p + p ^ 2) * (1 + 3 * p ^ 2) + 12) * (p ^ 2 * q + 12) :=
  abundancy_ceiling_sound hp hq

/-- At `p = 7`, `q₀ = 147`: the ceiling numerator `σ(7² · 147) + 12 = 8448 = 3 · 2816`. -/
theorem numMax_seven : (1 + 7 + 7 ^ 2) * (1 + 3 * 7 ^ 2) + 12 = 3 * 2816 := by decide

/-- At `p = 7`, `q₀ = 147`: the ceiling denominator `7² · 147 + 12 = 7215 = 3 · 2405`. -/
theorem denMax_seven : 7 ^ 2 * (3 * 7 ^ 2) + 12 = 3 * 2405 := by decide

/-- **`h_ab_upper` for `p = 7`** (`numMax = 2816`, `denMax = 2405`): if `q ≥ 147` and
`s = (1 + 7 + 7²)(1 + q) + 12` (the value of `σ(N)` under the σ-jump, `N = 7²q + 12`), then
`2405 · s ≤ 2816 · N`, i.e. `σ(N)/N ≤ 2816/2405`. -/
theorem h_ab_upper {q s : Nat} (hq : 147 ≤ q) (hs : s = (1 + 7 + 7 ^ 2) * (1 + q) + 12) :
    2405 * s ≤ 2816 * (7 ^ 2 * q + 12) := by
  have h := abundancy_ceiling_box (p := 7) (q := q) (by decide) hq
  rw [numMax_seven, denMax_seven, ← hs] at h
  omega

/-- `12 p² ≤ (p² + 12) · p(p - 1)` for `p ≥ 3`. -/
theorem floor_coeff {p : Nat} (hp : 3 ≤ p) :
    p ^ 2 * 12 ≤ (p ^ 2 + 12) * (p * (p - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  rw [Nat.add_sub_cancel]
  have h1 : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  have h2 : 2 * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right (m * m) hm
  have h3 : 2 * (m * (m * m)) ≤ m * (m * (m * m)) := Nat.mul_le_mul_right (m * (m * m)) hm
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm,
    Nat.mul_left_comm] at h1 h2 h3 ⊢
  omega

/-- **Totient floor.** For `p ≥ 3` and `1 ≤ q₀ ≤ q`:
`(p(p - 1)(q₀ - 1) + 12) · (p²q + 12) ≤ (p(p - 1)(q - 1) + 12) · (p²q₀ + 12)`,
i.e. `(φ(p²q₀) + 12) / (p²q₀ + 12) ≤ (φ(p²q) + 12) / (p²q + 12)` in the closed form. -/
theorem totient_floor_sound {p q₀ q : Nat} (hp : 3 ≤ p) (hq₀ : 1 ≤ q₀) (hq : q₀ ≤ q) :
    (p * (p - 1) * (q₀ - 1) + 12) * (p ^ 2 * q + 12) ≤
      (p * (p - 1) * (q - 1) + 12) * (p ^ 2 * q₀ + 12) := by
  have key := cross_antitone (X := p ^ 2) (Y := p ^ 2 + 12) (U := p * (p - 1)) (V := 12)
    (q₀ := q₀ - 1) (q := q - 1) (floor_coeff hp) (by omega)
  have e : ∀ r : Nat, 1 ≤ r → p ^ 2 * r + 12 = p ^ 2 * (r - 1) + (p ^ 2 + 12) := by
    intro r hr
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
    omega
  rw [e q (by omega), e q₀ hq₀, Nat.mul_comm (p * (p - 1) * (q₀ - 1) + 12),
    Nat.mul_comm (p * (p - 1) * (q - 1) + 12)]
  exact key

/-- **Totient floor for `p = 7`**: if `q ≥ 147` and `t = 7 · 6 · (q - 1) + 12` (the value of `φ(N)`
under the φ-jump, `N = 7²q + 12`), then `2048 · N ≤ 2405 · t`, i.e. `φ(N)/N ≥ 2048/2405`. -/
theorem h_phi_lower {q t : Nat} (hq : 147 ≤ q) (ht : t = 7 * (7 - 1) * (q - 1) + 12) :
    2048 * (7 ^ 2 * q + 12) ≤ 2405 * t := by
  have h := totient_floor_sound (p := 7) (q₀ := 147) (q := q) (by decide) (by decide) hq
  have e1 : 7 * (7 - 1) * (147 - 1) + 12 = 3 * 2048 := by decide
  rw [e1, denMax_seven, ← ht] at h
  omega

end PhiSigmaBox
