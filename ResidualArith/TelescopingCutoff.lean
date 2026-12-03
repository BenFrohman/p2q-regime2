/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Tactic

/-!
# ResidualArith.TelescopingCutoff: tail cutoffs for the `p = 7` square-free model

For `p = 7`, jumps give `49 σ(N) = 57 N + 2697`. If `N = x₁ ⋯ x_k` is square-free with
`σ(N) = (x₁ + 1) ⋯ (x_k + 1)`, the abundancy ratio is bounded by the telescoping product
`∏ (1 + 1/xᵢ) ≤ (1 + 1/r)^k` when every `xᵢ ≥ r`. So if `49 (r + 1)^k ≤ 57 r^k`, then
`49 ∏(xᵢ + 1) ≤ 57 ∏ xᵢ < 57 ∏ xᵢ + 2697`: no solution.

Proved here (numbers `xᵢ`, not nec. prime): `k = 6`, all `xᵢ ≥ 41`; `k = 7`, all `xᵢ ≥ 47`;
`k = 8`, all `xᵢ ≥ 53`; and the numeric thresholds of the inequality are `40`, `46`, `53`
(numeric thresholds `40`, `46`, `53`; first primes above them are `41`, `47`, `53`).

Scope: this is the square-free model only (all exponents `1`). It does **not** prove
`BoxEmpty 7 6/7/8`; those are the `decide +kernel` theorems of `PhiSigmaBox/RealBoxMain.lean`.
The residual remains open.
-/

namespace ResidualArith

/-- Telescoping step: if `r ≤ x` and `r > 0` then `(x + 1) r ≤ (r + 1) x`. -/
theorem step_le {r x : ℕ} (hr : 0 < r) (hx : r ≤ x) : (x + 1) * r ≤ (r + 1) * x := by
  nlinarith

/-- `∏ (x + 1) · r^n ≤ ∏ x · (r + 1)^n` for a list of length `n` of numbers `≥ r`. -/
theorem prod_tail_le {r : ℕ} (hr : 0 < r) :
    ∀ xs : List ℕ, (∀ x ∈ xs, r ≤ x) →
      (xs.map (· + 1)).prod * r ^ xs.length ≤ xs.prod * (r + 1) ^ xs.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx : r ≤ x := h x (by simp)
    have ih := prod_tail_le hr xs (fun y hy => h y (by simp [hy]))
    have hs := step_le hr hx
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc (x + 1) * (xs.map (· + 1)).prod * (r ^ xs.length * r)
        = ((x + 1) * r) * ((xs.map (· + 1)).prod * r ^ xs.length) := by ring
      _ ≤ ((r + 1) * x) * (xs.prod * (r + 1) ^ xs.length) := Nat.mul_le_mul hs ih
      _ = x * xs.prod * ((r + 1) ^ xs.length * (r + 1)) := by ring

/-- If `a (r + 1)^k ≤ b r^k` and `xs` has length `k`, all `≥ r > 0`, then
`a ∏(x + 1) ≤ b ∏ x`. -/
theorem tail_ceiling {a b r k : ℕ} (hr : 0 < r) (hab : a * (r + 1) ^ k ≤ b * r ^ k)
    (xs : List ℕ) (hlen : xs.length = k) (hge : ∀ x ∈ xs, r ≤ x) :
    a * (xs.map (· + 1)).prod ≤ b * xs.prod := by
  have h := prod_tail_le hr xs hge
  rw [hlen] at h
  have hpos : 0 < r ^ k := Nat.pow_pos hr
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc a * (xs.map (· + 1)).prod * r ^ k
      = a * ((xs.map (· + 1)).prod * r ^ k) := by ring
    _ ≤ a * (xs.prod * (r + 1) ^ k) := Nat.mul_le_mul_left _ h
    _ = xs.prod * (a * (r + 1) ^ k) := by ring
    _ ≤ xs.prod * (b * r ^ k) := Nat.mul_le_mul_left _ hab
    _ = b * xs.prod * r ^ k := by ring

/-- No `49 ∏(x+1) = 57 ∏ x + 2697` with `k` factors all `≥ r`, whenever the ceiling holds. -/
theorem no_hit_of_ceiling {r k : ℕ} (hr : 0 < r) (hab : 49 * (r + 1) ^ k ≤ 57 * r ^ k)
    (xs : List ℕ) (hlen : xs.length = k) (hge : ∀ x ∈ xs, r ≤ x) :
    49 * (xs.map (· + 1)).prod ≠ 57 * xs.prod + 2697 := by
  have := tail_ceiling hr hab xs hlen hge
  omega

/-- Ceiling at the thresholds. -/
theorem ceiling_k6 : 49 * (41 + 1) ^ 6 ≤ 57 * 41 ^ 6 := by norm_num
theorem ceiling_k7 : 49 * (47 + 1) ^ 7 ≤ 57 * 47 ^ 7 := by norm_num
theorem ceiling_k8 : 49 * (53 + 1) ^ 8 ≤ 57 * 53 ^ 8 := by norm_num

/-- The numeric thresholds of the ceiling are `40`, `46`, `53` (it holds there and fails one
below). The first *primes* at or above them are `41`, `47`, `53`, which are the cutoffs stated
for the first prime `r₁`. -/
theorem threshold_k6 : 49 * (40 + 1) ^ 6 ≤ 57 * 40 ^ 6 ∧ ¬ 49 * (39 + 1) ^ 6 ≤ 57 * 39 ^ 6 := by
  norm_num
theorem threshold_k7 : 49 * (46 + 1) ^ 7 ≤ 57 * 46 ^ 7 ∧ ¬ 49 * (45 + 1) ^ 7 ≤ 57 * 45 ^ 7 := by
  norm_num
theorem threshold_k8 : 49 * (53 + 1) ^ 8 ≤ 57 * 53 ^ 8 ∧ ¬ 49 * (52 + 1) ^ 8 ≤ 57 * 52 ^ 8 := by
  norm_num

/-- `41`, `47`, `53` are the first primes at or above `40`, `46`, `53`. -/
theorem first_primes :
    Nat.Prime 41 ∧ Nat.Prime 47 ∧ Nat.Prime 53 ∧ (∀ n, 40 ≤ n → n < 41 → ¬ Nat.Prime n) ∧
      (∀ n, 46 ≤ n → n < 47 → ¬ Nat.Prime n) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> intro n h1 h2 <;>
    interval_cases n <;> norm_num

/-- `k = 6`: no hit with every factor `≥ 41` (i.e. first factor `r₁ ≥ 41`). -/
theorem no_hit_k6 (xs : List ℕ) (hlen : xs.length = 6) (hge : ∀ x ∈ xs, 41 ≤ x) :
    49 * (xs.map (· + 1)).prod ≠ 57 * xs.prod + 2697 :=
  no_hit_of_ceiling (by norm_num) ceiling_k6 xs hlen hge

/-- `k = 7`: no hit with every factor `≥ 47`. -/
theorem no_hit_k7 (xs : List ℕ) (hlen : xs.length = 7) (hge : ∀ x ∈ xs, 47 ≤ x) :
    49 * (xs.map (· + 1)).prod ≠ 57 * xs.prod + 2697 :=
  no_hit_of_ceiling (by norm_num) ceiling_k7 xs hlen hge

/-- `k = 8`: no hit with every factor `≥ 53`. -/
theorem no_hit_k8 (xs : List ℕ) (hlen : xs.length = 8) (hge : ∀ x ∈ xs, 53 ≤ x) :
    49 * (xs.map (· + 1)).prod ≠ 57 * xs.prod + 2697 :=
  no_hit_of_ceiling (by norm_num) ceiling_k8 xs hlen hge

end ResidualArith
