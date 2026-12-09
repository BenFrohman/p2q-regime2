/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib

/-!
# ResidualArith.R2WideClosure: divisibility closes `r ≥ p^{3/2}`

Source: the file supplied by Benjamin Stanley Frohman (sha256
`2018bcb7030a060d310c8e2f5029908e9beb893cd92ac9fc9f14cb8ca046730f`). Every definition and every
theorem statement below is byte-identical to the supplied file. Proof text was changed only where
Lean `v4.26.0` rejected the supplied file (CI run 48278465558, job 148214362229):

* `import Mathlib` was added (the supplied file has no imports, but uses `by_contra`).
* `Int.mul_self_nonneg` (unknown constant, two uses) became Mathlib's `mul_self_nonneg`.
* `Int.mul_nonpos_of_nonneg_of_nonpos` became Mathlib's `mul_nonpos_of_nonneg_of_nonpos`.
* The proof of `r2_exact_identity` (`simp only [...]` then `ac_rfl`) did not close the goal
  (the distributed sides differ by subtraction, which `ac_rfl` cannot reorder); it is now `ring`.

Terminology (aligned with the ledger and the paper). The final theorem
`r_ge_three_halves_unconditionally_empty` shows that `r ^ 2 ∣ L(p)` with `p ≥ 5` forces
`r ^ 2 < p ^ 3`, i.e. the range `r ≥ p^{3/2}` is empty. In the supplied file this theorem was named
`wide_r2_unconditionally_empty` and its docstring called that range "Wide R2"; both are renamed here
(names only; the statements are unchanged). In this repository's ledger and paper, *wide R2* means
the strip `p < r < p^{3/2}` with `r² ∣ L(p)` and `(r - p)² ≥ 15p`, which stays open for `p > 10⁴`.
The module and namespace name `R2WideClosure` is kept so that earlier citations still resolve.
The same mathematics already exists in `ResidualArith/R2Bound.lean` under the names
`r2_exact_identity`, `r2_dvd_L`, `r2_sq_le_L_lt_cube`, `r2_sq_lt_cube`,
`r2_closes_ge_three_halves`.
-/

namespace R2WideClosure

/-- Cubic obstruction polynomial `L(p) = p^3 - p^2 - 12`. -/
def L (p : Int) : Int := p * p * p - p * p - 12

/-- Pure-core helper: for `p ≥ 5`, `p * p ≥ 25`. -/
theorem sq_ge_25 (p : Int) (hp : p ≥ 5) : p * p ≥ 25 := by
  have h1 : p * p ≥ 5 * p := Int.mul_le_mul_of_nonneg_right hp (by omega)
  omega

/-- Pure-core helper: for `p ≥ 5`, `p * p * p ≥ 5 * (p * p)`. -/
theorem cube_ge_five_sq (p : Int) (hp : p ≥ 5) : p * p * p ≥ 5 * (p * p) := by
  have hsq : 0 ≤ p * p := mul_self_nonneg p
  have h1 : p * (p * p) ≥ 5 * (p * p) := Int.mul_le_mul_of_nonneg_right hp hsq
  have hassoc : p * p * p = p * (p * p) := Int.mul_assoc p p p
  omega

/-- For every `p ≥ 5`, `L(p)` is strictly positive and strictly less than `p^3`. -/
theorem L_bounds (p : Int) (hp : p ≥ 5) :
    0 < L p ∧ L p < p * p * p := by
  unfold L
  have hsq : p * p ≥ 25 := sq_ge_25 p hp
  have hcube : p * p * p ≥ 5 * (p * p) := cube_ge_five_sq p hp
  constructor <;> omega

/-- Exact R2 Linear Invariant Identity (proved via `Int` ring normalization):
    `(p - 1)*(r^3 * s) - p*(r^2 * (r - 1) * (s - 1)) = r^2 * (p*(r - 1) + (p - r)*s)`. -/
theorem r2_exact_identity (p r s : Int) :
    (p - 1) * (r * r * r * s) - p * (r * r * (r - 1) * (s - 1)) =
    r * r * (p * (r - 1) + (p - r) * s) := by
  ring

/-- Unconditional R2 Divisibility: `r * r ∣ L(p)` for every R2 solution. -/
theorem r2_divides_L (p q r s : Int)
    (h_elim : (p - 1) * (p * p * q + 12) - p * (p * (p - 1) * (q - 1) + 12) = L p)
    (hN : p * p * q + 12 = r * r * r * s)
    (hP : p * (p - 1) * (q - 1) + 12 = r * r * (r - 1) * (s - 1)) :
    (r * r) ∣ L p := by
  rw [hN, hP, r2_exact_identity] at h_elim
  exact ⟨p * (r - 1) + (p - r) * s, h_elim.symm⟩

/-- **Closure of the range `r ≥ p^(3/2)` (All Primes p ≥ 5)**:
    Because `r^2 ∣ L(p)` and `0 < L(p) < p^3`, every R2 solution satisfies `r^2 < p^3`
    (i.e., `r < p^(3/2)`). Thus the range `r ≥ p^(3/2)` is EMPTY for ALL primes p ≥ 5. -/
theorem r_ge_three_halves_unconditionally_empty (p r k : Int)
    (hp : p ≥ 5) (heq : (r * r) * k = L p) :
    r * r < p * p * p := by
  have ⟨hL_pos, hL_lt⟩ := L_bounds p hp
  have hr2_nonneg : 0 ≤ r * r := mul_self_nonneg r
  have hr2_ne_zero : r * r ≠ 0 := by
    intro h0
    rw [h0, Int.zero_mul] at heq
    omega
  have hr2_pos : 0 < r * r := by omega
  have hk_pos : 1 ≤ k := by
    by_contra hle
    have hk0 : k ≤ 0 := by omega
    have hprod : (r * r) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr2_nonneg hk0
    omega
  have hr2_le : r * r ≤ (r * r) * k := by
    have h1 : (r * r) * 1 ≤ (r * r) * k := Int.mul_le_mul_of_nonneg_left hk_pos hr2_nonneg
    simpa [Int.mul_one] using h1
  omega

#print axioms r2_divides_L
#print axioms r_ge_three_halves_unconditionally_empty

end R2WideClosure
