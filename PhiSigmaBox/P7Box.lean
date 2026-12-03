/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import PhiSigmaBox.Box
import PhiSigmaBox.Formalized
import PhiSigmaBox.P7BoxDefs
import PhiSigmaBox.P7BoxCert
import PhiSigmaBox.RealBoxMain

/-!
# PhiSigmaBox.P7Box: the square-free boxes `(7, 6)`, `(7, 7)`, `(7, 8)`

`PhiSigmaBox/Formalized.lean` no longer requires `N` to be square-free in `BoxEmpty` (PR #12);
the real boxes are proved in `PhiSigmaBox/RealBoxMain.lean`. This file keeps its original
square-free statement, now named `BoxEmptySqfree` (the former definition of `BoxEmpty`, unchanged):

  `BoxEmptySqfree p k := ¬ ∃ q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 3 * p ^ 2 ≤ q ∧ Jumps (p ^ 2 * q) ∧`
  `  Squarefree (p ^ 2 * q + 12) ∧ (p ^ 2 * q + 12).primeFactors.card = k`.

The square-free search proves only `BoxEmptySqfree` (`box_empty_sqfree_7_6/7/8`). The theorems
`box_empty_7_6/7/8 : BoxEmpty 7 k` (no square-free restriction, the real box) are obtained from the
kernel-checked `PhiSigmaBox.Real.box_empty_7_6/7/8` of `PhiSigmaBox/RealBoxMain.lean`; nothing is weakened.

## Argument

Let `N = 7²q + 12` be square-free with prime factors `r₁ < ⋯ < r_k`. Then `N = ∏ rᵢ`,
`σ(N) = ∏ (rᵢ + 1)` and `φ(N) = ∏ (rᵢ - 1)`. The jump equations with the closed forms
`σ(7²q) = 57(q + 1)` and `φ(7²q) = 42(q - 1)` give

  `49 σ(N) = 57 N + 2697`,  `7 φ(N) + 282 = 6 N`,  `N ≥ 7215`  (`Final`).

Consequences used by the search:
* `57 N < 49 σ(N)` (`Final.sigma_gt`);
* `343 σ(N) φ(N) = 342 N² + 108 N - 760554 > 342 N²` (`Final.prod_gt`), since `N ≥ 7215`.

`dfs_sound`: if the search `dfs fuel m lo A S P` returns `true`, then no strictly increasing list
`L` of `m` primes, all `≥ lo`, satisfies `Final (A ∏ L) (S ∏ (L + 1)) (P ∏ (L - 1))`.
The certificates `dfs_cert_6`, `dfs_cert_7`, `dfs_cert_8` (`PhiSigmaBox/P7BoxCert.lean`) are
checked by `decide +kernel`.
-/

namespace PhiSigmaBox.P7

open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

/-- The square-free box `(p, k)`: the former definition of `BoxEmpty`, kept verbatim. -/
def BoxEmptySqfree (p k : ℕ) : Prop :=
  ¬ ∃ q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 3 * p ^ 2 ≤ q ∧ Jumps (p ^ 2 * q) ∧
    Squarefree (p ^ 2 * q + 12) ∧ (p ^ 2 * q + 12).primeFactors.card = k

/-- The exact equations for `N = A`, `σ(N) = S`, `φ(N) = P` in the box `p = 7`. -/
def Final (A S P : ℕ) : Prop := 49 * S = 57 * A + 2697 ∧ 7 * P + 282 = 6 * A ∧ 7215 ≤ A

theorem finalB_eq_true_iff (A S P : ℕ) : finalB A S P = true ↔ Final A S P := by
  simp [finalB, Final, and_assoc]

theorem Final.sigma_gt {A S P : ℕ} (h : Final A S P) : 57 * A < 49 * S := by
  obtain ⟨h1, -, -⟩ := h
  omega

theorem Final.prod_gt {A S P : ℕ} (h : Final A S P) : 342 * (A * A) < 343 * S * P := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : (49 * S : ℤ) = 57 * A + 2697 := by exact_mod_cast h1
  have h2' : (7 * P : ℤ) = 6 * A - 282 := by
    have : (7 * P + 282 : ℤ) = 6 * A := by exact_mod_cast h2
    linarith
  have key : (343 * S * P : ℤ) = 342 * (A * A) + 108 * A - 760554 := by
    linear_combination (7 * P : ℤ) * h1' + (57 * A + 2697 : ℤ) * h2'
  have h3' : (7215 : ℤ) ≤ A := by exact_mod_cast h3
  have : (342 * (A * A) : ℤ) < 343 * S * P := by rw [key]; linarith
  exact_mod_cast this

/-- If every `x ∈ L` is `≥ r`, then `∏ (x + 1) · r^|L| ≤ (r + 1)^|L| · ∏ x`. -/
theorem stop_prod (r : ℕ) : ∀ L : List ℕ, (∀ x ∈ L, r ≤ x) →
    (L.map (· + 1)).prod * r ^ L.length ≤ (r + 1) ^ L.length * L.prod
  | [], _ => by simp
  | x :: L, h => by
    have hx : r ≤ x := h x (by simp)
    have ih := stop_prod r L (fun y hy => h y (by simp [hy]))
    have hx' : (x + 1) * r ≤ (r + 1) * x := by nlinarith
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc (x + 1) * (L.map (· + 1)).prod * (r ^ L.length * r)
        = ((x + 1) * r) * ((L.map (· + 1)).prod * r ^ L.length) := by ring
      _ ≤ ((r + 1) * x) * ((r + 1) ^ L.length * L.prod) := Nat.mul_le_mul hx' ih
      _ = (r + 1) ^ L.length * (r + 1) * (x * L.prod) := by ring

/-- `∏ (x + 1) · ∏ (x - 1) ≤ (∏ x)²`. -/
theorem sq_prod : ∀ L : List ℕ,
    (L.map (· + 1)).prod * (L.map (· - 1)).prod ≤ L.prod * L.prod
  | [] => by simp
  | x :: L => by
    have ih := sq_prod L
    have hx : (x + 1) * (x - 1) ≤ x * x := by
      rcases x with _ | x
      · simp
      · simp only [Nat.add_sub_cancel]
        nlinarith
    simp only [List.map_cons, List.prod_cons]
    calc (x + 1) * (L.map (· + 1)).prod * ((x - 1) * (L.map (· - 1)).prod)
        = ((x + 1) * (x - 1)) * ((L.map (· + 1)).prod * (L.map (· - 1)).prod) := by ring
      _ ≤ (x * x) * (L.prod * L.prod) := Nat.mul_le_mul hx ih
      _ = x * L.prod * (x * L.prod) := by ring

/-- Admissible lists: `m` primes, strictly increasing, all `≥ lo`. -/
def Adm (m lo : ℕ) (L : List ℕ) : Prop :=
  L.length = m ∧ L.Pairwise (· < ·) ∧ ∀ x ∈ L, lo ≤ x ∧ x.Prime

/-- The list `L` completes the prefix `(A, S, P)` to a solution. -/
def Good (A S P : ℕ) (L : List ℕ) : Prop :=
  Final (A * L.prod) (S * (L.map (· + 1)).prod) (P * (L.map (· - 1)).prod)

theorem loopB_sound {child stop : ℕ → Bool} {m : ℕ} {G : List ℕ → Prop}
    (hstop : ∀ r, stop r = true → ∀ L : List ℕ, L.length = m + 1 → (∀ x ∈ L, r ≤ x) → ¬ G L)
    (hchild : ∀ r, child r = true → ∀ L : List ℕ, Adm m (r + 1) L → r.Prime → ¬ G (r :: L)) :
    ∀ fuel r, loopB child stop r fuel = true → ∀ L, Adm (m + 1) r L → ¬ G L := by
  intro fuel
  induction fuel with
  | zero => intro r h; simp [loopB] at h
  | succ n ih =>
    intro r h L hL
    simp only [loopB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hc, hl⟩
    · exact hstop r h L hL.1 (fun x hx => (hL.2.2 x hx).1)
    · obtain ⟨hlen, hpw, hmem⟩ := hL
      match L, hlen, hpw, hmem with
      | [], hlen, _, _ => simp at hlen
      | x :: L', hlen, hpw, hmem =>
        have hxr : r ≤ x := (hmem x (by simp)).1
        have hxp : x.Prime := (hmem x (by simp)).2
        have hlt : ∀ y ∈ L', x < y := (List.pairwise_cons.1 hpw).1
        rcases Nat.eq_or_lt_of_le hxr with hxr | hxr
        · subst hxr
          refine hchild r hc L' ⟨?_, (List.pairwise_cons.1 hpw).2, ?_⟩ hxp
          · simpa using hlen
          · intro y hy
            exact ⟨hlt y hy, (hmem y (by simp [hy])).2⟩
        · refine ih (r + 1) hl (x :: L') ⟨hlen, hpw, ?_⟩
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨hxr, hxp⟩
          · have := hlt y hy
            exact ⟨by omega, (hmem y (by simp [hy])).2⟩

/-- **Soundness of the search.** -/
theorem dfs_sound (fuel : ℕ) : ∀ m lo A S P, dfs fuel m lo A S P = true →
    ∀ L, Adm m lo L → ¬ Good A S P L := by
  intro m
  induction m with
  | zero =>
    intro lo A S P h L hL hG
    obtain ⟨hlen, -, -⟩ := hL
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    have hf : finalB A S P = true := (finalB_eq_true_iff _ _ _).2 (by simpa [Good] using hG)
    simp [dfs, hf] at h
  | succ m ih =>
    intro lo A S P h
    simp only [dfs] at h
    refine loopB_sound (G := Good A S P) ?_ ?_ fuel lo h
    · intro r hr L hlen hge hG
      simp only [stopB, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨hr0, hr⟩ := hr
      unfold Good at hG
      have h1 := Final.sigma_gt hG
      have h2 := stop_prod r L hge
      rw [hlen] at h2
      have hpos : 0 < r ^ (m + 1) := Nat.pow_pos hr0
      have hA : 57 * (A * L.prod) * r ^ (m + 1) <
          49 * (S * (L.map (· + 1)).prod) * r ^ (m + 1) := Nat.mul_lt_mul_of_pos_right h1 hpos
      have hB : 49 * (S * (L.map (· + 1)).prod) * r ^ (m + 1) ≤
          57 * (A * L.prod) * r ^ (m + 1) := by
        calc 49 * (S * (L.map (· + 1)).prod) * r ^ (m + 1)
            = 49 * S * ((L.map (· + 1)).prod * r ^ (m + 1)) := by ring
          _ ≤ 49 * S * ((r + 1) ^ (m + 1) * L.prod) := Nat.mul_le_mul_left _ h2
          _ = (49 * S * (r + 1) ^ (m + 1)) * L.prod := by ring
          _ ≤ (57 * A * r ^ (m + 1)) * L.prod := Nat.mul_le_mul_right _ hr
          _ = 57 * (A * L.prod) * r ^ (m + 1) := by ring
      exact absurd (lt_of_lt_of_le hA hB) (lt_irrefl _)
    · intro r hc L hL hr hG
      simp only [Bool.or_eq_true] at hc
      rcases hc with hp | hd
      · simp only [pruneB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
        rcases hp with hp | hp
        · rw [(isPrimeB_iff r).2 hr] at hp
          exact Bool.noConfusion hp
        · unfold Good at hG
          have h2 := Final.prod_gt hG
          simp only [List.map_cons, List.prod_cons] at h2
          have hsq := sq_prod L
          have hA : 342 * ((A * r) * (A * r)) * (L.prod * L.prod) <
              343 * (S * (r + 1)) * (P * (r - 1)) *
                ((L.map (· + 1)).prod * (L.map (· - 1)).prod) := by
            calc 342 * ((A * r) * (A * r)) * (L.prod * L.prod)
                = 342 * (A * (r * L.prod) * (A * (r * L.prod))) := by ring
              _ < 343 * (S * ((r + 1) * (L.map (· + 1)).prod)) *
                  (P * ((r - 1) * (L.map (· - 1)).prod)) := h2
              _ = 343 * (S * (r + 1)) * (P * (r - 1)) *
                  ((L.map (· + 1)).prod * (L.map (· - 1)).prod) := by ring
          have hB : 343 * (S * (r + 1)) * (P * (r - 1)) *
                ((L.map (· + 1)).prod * (L.map (· - 1)).prod) ≤
              342 * ((A * r) * (A * r)) * (L.prod * L.prod) :=
            Nat.mul_le_mul hp hsq
          exact absurd (lt_of_lt_of_le hA hB) (lt_irrefl _)
      · refine ih (r + 1) (A * r) (S * (r + 1)) (P * (r - 1)) hd L hL ?_
        unfold Good at hG ⊢
        simpa only [List.map_cons, List.prod_cons, ← mul_assoc] using hG

/-- `∏` over `Finset.sort` equals the `Finset.prod`. -/
theorem sort_map_prod (T : Finset ℕ) (f : ℕ → ℕ) :
    ((T.sort (· ≤ ·)).map f).prod = ∏ x ∈ T, f x := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq T (· ≤ ·), Multiset.map_coe,
    Multiset.prod_coe]

/-- A point of the box `(7, k)` gives an admissible list completing the empty prefix. -/
theorem good_of_box {k q : ℕ} (hq : q.Prime) (h7q : 7 ≠ q) (h3 : 3 * 7 ^ 2 ≤ q)
    (hJ : Jumps (7 ^ 2 * q)) (hsq : Squarefree (7 ^ 2 * q + 12))
    (hk : (7 ^ 2 * q + 12).primeFactors.card = k) :
    ∃ L, Adm k 2 L ∧ Good 1 1 1 L := by
  have hp7 : (7 : ℕ).Prime := by norm_num
  obtain ⟨hφ, hσ⟩ := (jumps_iff_forms hp7 hq h7q).1 hJ
  have h147 : 147 ≤ q := by norm_num at h3; exact h3
  set N := 7 ^ 2 * q + 12 with hN
  set T := N.primeFactors with hT
  refine ⟨T.sort (· ≤ ·), ⟨by simp [hk], ?_, ?_⟩, ?_⟩
  · exact ((Finset.pairwise_sort T (· ≤ ·)).and (Finset.sort_nodup T (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  · intro x hx
    have hx' : x ∈ T := (Finset.mem_sort _).1 hx
    have hxp := Nat.prime_of_mem_primeFactors hx'
    exact ⟨hxp.two_le, hxp⟩
  · have hN0 : ∏ x ∈ T, x = N := Nat.prod_primeFactors_of_squarefree hsq
    have hS : ∏ x ∈ T, (x + 1) = σ 1 N := by
      rw [← IsMultiplicative.prod_primeFactors isMultiplicative_sigma hsq]
      refine Finset.prod_congr rfl (fun x hx => ?_)
      have hxp := Nat.prime_of_mem_primeFactors hx
      rw [sigma_one_apply, hxp.divisors, Finset.sum_pair hxp.one_lt.ne]
      ring
    have hP : ∏ x ∈ T, (x - 1) = φ N := by
      rw [Nat.totient_eq_prod_factorization hsq.ne_zero,
        Nat.prod_factorization_eq_prod_primeFactors]
      refine Finset.prod_congr rfl (fun x hx => ?_)
      have hxp := Nat.prime_of_mem_primeFactors hx
      rw [Nat.factorization_eq_one_of_squarefree hsq hxp (Nat.dvd_of_mem_primeFactors hx)]
      simp
    have hL : (T.sort (· ≤ ·)).prod = N := by
      have := sort_map_prod T _root_.id
      simpa [hN0] using this
    unfold Good Final
    rw [sort_map_prod, sort_map_prod, hL, hS, hP, hσ, hφ]
    simp only [one_mul, sigmaForm, phiForm, hN]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> omega

/-- Any kernel certificate `dfs fuel k 2 1 1 1 = true` proves `BoxEmptySqfree 7 k`. -/
theorem boxEmpty_seven_of_dfs {fuel k : ℕ} (h : dfs fuel k 2 1 1 1 = true) :
    BoxEmptySqfree 7 k := by
  rintro ⟨q, -, hq, h7q, h3, hJ, hsq, hk⟩
  obtain ⟨L, hL, hG⟩ := good_of_box hq h7q h3 hJ hsq hk
  exact dfs_sound fuel k 2 1 1 1 h L hL hG

/-- **The square-free box `(7, 6)` is empty.** -/
theorem box_empty_sqfree_7_6 : BoxEmptySqfree 7 6 := boxEmpty_seven_of_dfs dfs_cert_6

/-- **The square-free box `(7, 7)` is empty.** -/
theorem box_empty_sqfree_7_7 : BoxEmptySqfree 7 7 := boxEmpty_seven_of_dfs dfs_cert_7

/-- **The square-free box `(7, 8)` is empty.** -/
theorem box_empty_sqfree_7_8 : BoxEmptySqfree 7 8 := boxEmpty_seven_of_dfs dfs_cert_8

/-- **The real box `(7, 6)` is empty** (no square-free restriction), from `PhiSigmaBox.Real`. -/
theorem box_empty_7_6 : BoxEmpty 7 6 := PhiSigmaBox.Real.box_empty_7_6

/-- **The real box `(7, 7)` is empty** (no square-free restriction), from `PhiSigmaBox.Real`. -/
theorem box_empty_7_7 : BoxEmpty 7 7 := PhiSigmaBox.Real.box_empty_7_7

/-- **The real box `(7, 8)` is empty** (no square-free restriction), from `PhiSigmaBox.Real`. -/
theorem box_empty_7_8 : BoxEmpty 7 8 := PhiSigmaBox.Real.box_empty_7_8

end PhiSigmaBox.P7
