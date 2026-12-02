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

Every declaration here is proved with core `Nat` lemmas, `rw`, induction and `decide` on
closed numerals, without `simp` or `omega`, so `#print axioms` reports no axioms for each of them.
`h_ab_upper` and `h_phi_lower` are proved directly by induction on `147 ≤ q`, not derived in
Lean from the general lemmas; their constants are the `p = 7`, `q₀ = 147` values of the general
ceiling and floor divided by `3` (`numMax_seven`, `denMax_seven`).

These are bounds only. Nothing here proves `BoxEmpty 7 6`, `BoxEmpty 7 7`, `BoxEmpty 7 8` or any
other box, and the residual remains open.
-/

namespace PhiSigmaBox

/-- `(a + b) c = a c + b c`, proved from `Nat.mul_add` and `Nat.mul_comm` only. -/
theorem add_mul_core (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

/-- `(a b) c = a (b c)`, by induction on `c`. -/
theorem mul_assoc_core (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

/-- `p² = p p`. -/
theorem sq_core (p : Nat) : p ^ 2 = p * p := by
  show 1 * p * p = p * p
  rw [Nat.one_mul]

/-- Cross-multiplied antitonicity of `q ↦ (X q + Y) / (U q + V)` when `X V ≤ Y U`. -/
theorem cross_antitone {X Y U V q₀ q : Nat} (hXV : X * V ≤ Y * U) (hq : q₀ ≤ q) :
    (X * q + Y) * (U * q₀ + V) ≤ (X * q₀ + Y) * (U * q + V) := by
  induction hq with
  | refl => exact Nat.le_refl _
  | @step q _ ih =>
    have e1 : (X * (q + 1) + Y) * (U * q₀ + V) =
        (X * q + Y) * (U * q₀ + V) + X * (U * q₀ + V) := by
      rw [Nat.mul_add X q 1, Nat.mul_one, Nat.add_right_comm _ X Y, add_mul_core _ X _]
    have e2 : (X * q₀ + Y) * (U * (q + 1) + V) =
        (X * q₀ + Y) * (U * q + V) + (X * q₀ + Y) * U := by
      rw [Nat.mul_add U q 1, Nat.mul_one, Nat.add_right_comm _ U V, Nat.mul_add _ _ U]
    have key : X * (U * q₀ + V) ≤ (X * q₀ + Y) * U := by
      rw [Nat.mul_add X _ V, add_mul_core _ Y U, Nat.mul_comm U q₀, ← mul_assoc_core X q₀ U]
      exact Nat.add_le_add_left hXV _
    rw [e1, e2]
    exact Nat.add_le_add ih key

/-- `12 (1 + p + p²) ≤ p² (1 + p + p² + 12)` for `p ≥ 3`. -/
theorem ceiling_coeff {p : Nat} (hp : 3 ≤ p) :
    (1 + p + p ^ 2) * 12 ≤ (1 + p + p ^ 2 + 12) * p ^ 2 := by
  cases hp with
  | refl => exact Nat.le_of_ble_eq_true rfl
  | @step m h3 =>
    have h4 : 4 ≤ m + 1 := Nat.succ_le_succ h3
    have h12 : 12 ≤ (m + 1) ^ 2 :=
      Nat.le_trans (Nat.le_of_ble_eq_true rfl : 12 ≤ 4 * 4)
        (Nat.le_trans (Nat.mul_le_mul h4 h4) (Nat.le_of_eq (sq_core (m + 1)).symm))
    exact Nat.le_trans (Nat.mul_le_mul_left _ h12) (Nat.mul_le_mul_right _ (Nat.le_add_right _ 12))

/-- **Abundancy ceiling.** For `p ≥ 3` and `q₀ ≤ q`:
`((1 + p + p²)(1 + q) + 12) · (p²q₀ + 12) ≤ ((1 + p + p²)(1 + q₀) + 12) · (p²q + 12)`,
i.e. `(σ(p²q) + 12) / (p²q + 12) ≤ (σ(p²q₀) + 12) / (p²q₀ + 12)` in the closed form. -/
theorem abundancy_ceiling_sound {p q₀ q : Nat} (hp : 3 ≤ p) (hq : q₀ ≤ q) :
    ((1 + p + p ^ 2) * (1 + q) + 12) * (p ^ 2 * q₀ + 12) ≤
      ((1 + p + p ^ 2) * (1 + q₀) + 12) * (p ^ 2 * q + 12) := by
  have key := cross_antitone (X := 1 + p + p ^ 2) (Y := 1 + p + p ^ 2 + 12) (U := p ^ 2)
    (V := 12) (ceiling_coeff hp) hq
  have e : ∀ r : Nat, (1 + p + p ^ 2) * (1 + r) + 12 = (1 + p + p ^ 2) * r + (1 + p + p ^ 2 + 12) :=
    fun r => by
      rw [Nat.mul_add _ 1 r, Nat.mul_one, Nat.add_comm (1 + p + p ^ 2) _, Nat.add_assoc]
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
  subst hs
  induction hq with
  | refl => exact Nat.le_of_ble_eq_true rfl
  | @step q _ ih =>
    have e1 : 2405 * ((1 + 7 + 7 ^ 2) * (1 + (q + 1)) + 12) =
        2405 * ((1 + 7 + 7 ^ 2) * (1 + q) + 12) + 2405 * ((1 + 7 + 7 ^ 2) * 1) := by
      rw [← Nat.add_assoc 1 q 1, Nat.mul_add (1 + 7 + 7 ^ 2) (1 + q) 1,
        Nat.add_right_comm _ ((1 + 7 + 7 ^ 2) * 1),
        Nat.mul_add 2405 _ ((1 + 7 + 7 ^ 2) * 1)]
    have e2 : 2816 * (7 ^ 2 * (q + 1) + 12) = 2816 * (7 ^ 2 * q + 12) + 2816 * (7 ^ 2 * 1) := by
      rw [Nat.mul_add (7 ^ 2) q 1, Nat.add_right_comm _ (7 ^ 2 * 1),
        Nat.mul_add 2816 _ (7 ^ 2 * 1)]
    rw [e1, e2]
    exact Nat.add_le_add ih (Nat.le_of_ble_eq_true rfl)

/-- `12 p² ≤ (p² + 12) · p(p - 1)` for `p ≥ 3`. -/
theorem floor_coeff {p : Nat} (hp : 3 ≤ p) :
    p ^ 2 * 12 ≤ (p ^ 2 + 12) * (p * (p - 1)) := by
  cases hp with
  | refl => exact Nat.le_of_ble_eq_true rfl
  | @step k h3 =>
    show (k + 1) ^ 2 * 12 ≤ ((k + 1) ^ 2 + 12) * ((k + 1) * k)
    have h12 : 12 ≤ (k + 1) * k :=
      Nat.le_trans (Nat.le_of_ble_eq_true rfl : 12 ≤ 4 * 3)
        (Nat.mul_le_mul (Nat.succ_le_succ h3) h3)
    exact Nat.le_trans (Nat.mul_le_mul_left _ h12)
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ 12))

/-- **Totient floor.** For `p ≥ 3` and `1 ≤ q₀ ≤ q`:
`(p(p - 1)(q₀ - 1) + 12) · (p²q + 12) ≤ (p(p - 1)(q - 1) + 12) · (p²q₀ + 12)`,
i.e. `(φ(p²q₀) + 12) / (p²q₀ + 12) ≤ (φ(p²q) + 12) / (p²q + 12)` in the closed form. -/
theorem totient_floor_sound {p q₀ q : Nat} (hp : 3 ≤ p) (hq₀ : 1 ≤ q₀) (hq : q₀ ≤ q) :
    (p * (p - 1) * (q₀ - 1) + 12) * (p ^ 2 * q + 12) ≤
      (p * (p - 1) * (q - 1) + 12) * (p ^ 2 * q₀ + 12) := by
  match q₀, q, hq₀, hq with
  | j₀ + 1, j + 1, _, hq =>
    have key := cross_antitone (X := p ^ 2) (Y := p ^ 2 + 12) (U := p * (p - 1)) (V := 12)
      (q₀ := j₀) (q := j) (floor_coeff hp) (Nat.le_of_succ_le_succ hq)
    have e : ∀ r : Nat, p ^ 2 * (r + 1) + 12 = p ^ 2 * r + (p ^ 2 + 12) := fun r => by
      rw [Nat.mul_add _ r 1, Nat.mul_one, Nat.add_assoc]
    show (p * (p - 1) * j₀ + 12) * (p ^ 2 * (j + 1) + 12) ≤
      (p * (p - 1) * j + 12) * (p ^ 2 * (j₀ + 1) + 12)
    rw [e j, e j₀, Nat.mul_comm (p * (p - 1) * j₀ + 12), Nat.mul_comm (p * (p - 1) * j + 12)]
    exact key

/-- **Totient floor for `p = 7`**: if `q ≥ 147` and `t = 7 · 6 · (q - 1) + 12` (the value of `φ(N)`
under the φ-jump, `N = 7²q + 12`), then `2048 · N ≤ 2405 · t`, i.e. `φ(N)/N ≥ 2048/2405`. -/
theorem h_phi_lower {q t : Nat} (hq : 147 ≤ q) (ht : t = 7 * (7 - 1) * (q - 1) + 12) :
    2048 * (7 ^ 2 * q + 12) ≤ 2405 * t := by
  subst ht
  induction hq with
  | refl => exact Nat.le_of_ble_eq_true rfl
  | @step q hq ih =>
    match q, hq, ih with
    | m + 1, _, ih =>
      have e1 : 2405 * (7 * (7 - 1) * (m + 1) + 12) =
          2405 * (7 * (7 - 1) * m + 12) + 2405 * (7 * (7 - 1) * 1) := by
        rw [Nat.mul_add (7 * (7 - 1)) m 1, Nat.add_right_comm _ (7 * (7 - 1) * 1),
          Nat.mul_add 2405 _ (7 * (7 - 1) * 1)]
      have e2 : 2048 * (7 ^ 2 * (m + 1 + 1) + 12) =
          2048 * (7 ^ 2 * (m + 1) + 12) + 2048 * (7 ^ 2 * 1) := by
        rw [Nat.mul_add (7 ^ 2) (m + 1) 1, Nat.add_right_comm _ (7 ^ 2 * 1),
          Nat.mul_add 2048 _ (7 ^ 2 * 1)]
      show 2048 * (7 ^ 2 * (m + 1 + 1) + 12) ≤ 2405 * (7 * (7 - 1) * (m + 1) + 12)
      rw [e1, e2]
      exact Nat.add_le_add ih (Nat.le_of_ble_eq_true rfl)

end PhiSigmaBox
