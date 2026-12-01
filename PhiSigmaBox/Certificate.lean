/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib

/-!
# PhiSigmaBox.Certificate: `σ` and `φ` of `N = p²q`

For distinct primes `p, q` and `N = p²q`:

* `sixDivisors p q = [1, p, p², q, pq, p²q]` has no duplicates (`sixDivisors_nodup`) and is a
  permutation of the divisor list of `N` (`sixDivisors_perm`), so the sums agree
  (`perm_sum_eq`, `List.sum_cons`), giving `σ(N) = (1 + p + p²)(1 + q)` (`sigma_eq`).
* `totient_identity`: `p²q - pq - p² + p = p(p - 1)(q - 1)` in `ℕ`, and
  `φ(N) = p(p - 1)(q - 1)` (`totient_eq`, `totient_eq_expanded`).
* `sumDivFrom n d fuel`: a fuel-bounded divisor-sum scan. `sumDivFrom_scan` (induction on fuel)
  gives its closed form, `sumDivFrom_eq_sigma` connects it to `σ`, `sumDivFrom_classify` rewrites
  each term with `sixContrib` / `isDivisorForm`, and `checkSigma_sound` connects the Boolean
  output of `checkSigma` to `σ`.

Notation: `σ` is `ArithmeticFunction.sigma` and `φ` is `Nat.totient`.
-/

namespace PhiSigmaBox

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

/-- The explicit list of the six positive divisors of `p ^ 2 * q`. -/
def sixDivisors (p q : ℕ) : List ℕ := [1, p, p ^ 2, q, p * q, p ^ 2 * q]

/-- Permuted lists have equal sums. -/
theorem perm_sum_eq {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := h.sum_eq

/-- The sum of the six divisors, by `List.sum_cons`. -/
theorem sum_sixDivisors (p q : ℕ) : (sixDivisors p q).sum = (1 + p + p ^ 2) * (1 + q) := by
  simp only [sixDivisors, List.sum_cons, List.sum_nil]
  ring

/-- `d` is one of `1, p, p², q, pq, p²q`. -/
def isDivisorForm (p q d : ℕ) : Prop :=
  d = 1 ∨ d = p ∨ d = p ^ 2 ∨ d = q ∨ d = p * q ∨ d = p ^ 2 * q

instance (p q d : ℕ) : Decidable (isDivisorForm p q d) := by
  unfold isDivisorForm; infer_instance

/-- Contribution of `d` to the divisor sum of `p²q`. -/
def sixContrib (p q d : ℕ) : ℕ := if isDivisorForm p q d then d else 0

theorem mem_sixDivisors_iff {p q d : ℕ} : d ∈ sixDivisors p q ↔ isDivisorForm p q d := by
  simp only [sixDivisors, isDivisorForm, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false]

section Primes

variable {p q : ℕ}

/-- The strict inequalities between the six divisors. -/
theorem six_lt_facts (hp : p.Prime) (hq : q.Prime) :
    1 < p ∧ p < p ^ 2 ∧ 1 < q ∧ p < p * q ∧ q < p * q ∧ p ^ 2 < p ^ 2 * q ∧
      p * q < p ^ 2 * q := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have a : p * 2 ≤ p * p := Nat.mul_le_mul (le_refl p) hp2
  have b : p * 2 ≤ p * q := Nat.mul_le_mul (le_refl p) hq2
  have c : 2 * q ≤ p * q := Nat.mul_le_mul hp2 (le_refl q)
  have d : p ^ 2 * 2 ≤ p ^ 2 * q := Nat.mul_le_mul (le_refl _) hq2
  have e : 2 * (p * q) ≤ p * (p * q) := Nat.mul_le_mul hp2 (le_refl _)
  have hsq : p ^ 2 = p * p := sq p
  have hp20 : 0 < p ^ 2 := pow_pos (by omega) 2
  have hpq0 : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hassoc : p ^ 2 * q = p * (p * q) := by ring
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The six divisors are pairwise distinct. -/
theorem sixDivisors_nodup (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (sixDivisors p q).Nodup := by
  obtain ⟨h1p, hpp2, h1q, hppq, hqpq, hp2p2q, hpqp2q⟩ := six_lt_facts hp hq
  have hp2q : p ^ 2 ≠ q := by
    intro h
    have hdvd : p ∣ q := ⟨p, by rw [← h, sq]⟩
    rcases (Nat.dvd_prime hq).1 hdvd with h' | h'
    · omega
    · exact hpq h'
  have hp2pq : p ^ 2 ≠ p * q := by
    intro h
    rw [sq] at h
    exact hpq (Nat.eq_of_mul_eq_mul_left (by omega) h)
  unfold sixDivisors
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_,
    List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] <;>
    (repeat' constructor) <;>
    first
      | omega
      | exact hpq
      | exact hp2q
      | exact hp2pq

/-- `isDivisorForm`: the divisors of `p²q` are exactly `1, p, p², q, pq, p²q`. -/
theorem dvd_iff_isDivisorForm (hp : p.Prime) (hq : q.Prime) {d : ℕ} :
    d ∣ p ^ 2 * q ↔ isDivisorForm p q d := by
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.1 h
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 ha
    rcases (Nat.dvd_prime hq).1 hb with rfl | rfl
    · interval_cases i <;> simp [isDivisorForm]
    · interval_cases i <;> simp [isDivisorForm]
  · rintro (h | h | h | h | h | h)
    · exact ⟨p ^ 2 * q, by subst h; ring⟩
    · exact ⟨p * q, by subst h; ring⟩
    · exact ⟨q, by subst h; ring⟩
    · exact ⟨p ^ 2, by subst h; ring⟩
    · exact ⟨p, by subst h; ring⟩
    · exact ⟨1, by subst h; ring⟩

theorem divisors_eq (hp : p.Prime) (hq : q.Prime) :
    Nat.divisors (p ^ 2 * q) = (sixDivisors p q).toFinset := by
  have hN : p ^ 2 * q ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero
  ext d
  rw [Nat.mem_divisors, List.mem_toFinset, mem_sixDivisors_iff, ← dvd_iff_isDivisorForm hp hq]
  exact ⟨fun h => h.1, fun h => ⟨h, hN⟩⟩

/-- The explicit six-element list is a permutation of the divisor list of `p²q`. -/
theorem sixDivisors_perm (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (sixDivisors p q).Perm (Nat.divisors (p ^ 2 * q)).toList :=
  (List.perm_ext_iff_of_nodup (sixDivisors_nodup hp hq hpq) (Finset.nodup_toList _)).2
    fun d => by rw [Finset.mem_toList, divisors_eq hp hq, List.mem_toFinset]

/-- `σ(p²q) = (1 + p + p²)(1 + q)`. -/
theorem sigma_eq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    σ 1 (p ^ 2 * q) = (1 + p + p ^ 2) * (1 + q) := by
  rw [sigma_one_apply, ← Finset.sum_toList, ← perm_sum_eq (sixDivisors_perm hp hq hpq),
    sum_sixDivisors]

/-- `p²q - pq - p² + p = p(p - 1)(q - 1)` in `ℕ`. -/
theorem totient_identity (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) :
    p ^ 2 * q - p * q - p ^ 2 + p = p * (p - 1) * (q - 1) := by
  have h0 : p + q ≤ p * q := by nlinarith
  have h1 : p * (p + q) ≤ p * (p * q) := Nat.mul_le_mul (le_refl p) h0
  have h4 : p ^ 2 + p * q ≤ p ^ 2 * q := by nlinarith
  have h2 : p * q ≤ p ^ 2 * q := by omega
  have h3 : p ^ 2 ≤ p ^ 2 * q - p * q := by omega
  zify [h2, h3, (by omega : 1 ≤ p), (by omega : 1 ≤ q)]
  ring

/-- `φ(p²q) = p(p - 1)(q - 1)`. -/
theorem totient_eq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    φ (p ^ 2 * q) = p * (p - 1) * (q - 1) := by
  have hcop : Nat.Coprime (p ^ 2) q := Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).2 hpq)
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by norm_num), Nat.totient_prime hq]
  norm_num

/-- `φ(p²q) = p²q - pq - p² + p`. -/
theorem totient_eq_expanded (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    φ (p ^ 2 * q) = p ^ 2 * q - p * q - p ^ 2 + p := by
  rw [totient_eq hp hq hpq, totient_identity hp.two_le hq.two_le]

end Primes

/-- Fuel-bounded divisor-sum scan: the sum of the divisors of `n` among
`d, d + 1, …, d + fuel - 1`. -/
def sumDivFrom (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | d, fuel + 1 => (if d ∣ n then d else 0) + sumDivFrom n (d + 1) fuel

/-- Scan lemma, by induction on fuel. -/
theorem sumDivFrom_scan (n : ℕ) (d fuel : ℕ) :
    sumDivFrom n d fuel = ∑ i ∈ range fuel, if d + i ∣ n then d + i else 0 := by
  induction fuel generalizing d with
  | zero => simp [sumDivFrom]
  | succ k ih =>
    have hs : (∑ i ∈ range k, if d + 1 + i ∣ n then d + 1 + i else 0) =
        ∑ i ∈ range k, if d + (i + 1) ∣ n then d + (i + 1) else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [show d + 1 + i = d + (i + 1) by omega]
    simp only [sumDivFrom]
    rw [Finset.sum_range_succ', ih, hs, Nat.add_zero]
    exact Nat.add_comm _ _

/-- The full scan computes `σ`. -/
theorem sumDivFrom_eq_sigma {n : ℕ} (hn : n ≠ 0) : sumDivFrom n 0 (n + 1) = σ 1 n := by
  rw [sumDivFrom_scan, sigma_one_apply, ← Nat.filter_dvd_eq_divisors hn, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.zero_add]

/-- Classification: on `n = p²q` each scan term is `sixContrib`. -/
theorem sumDivFrom_classify {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (d fuel : ℕ) :
    sumDivFrom (p ^ 2 * q) d fuel = ∑ i ∈ range fuel, sixContrib p q (d + i) := by
  rw [sumDivFrom_scan]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold sixContrib
  by_cases h : d + i ∣ p ^ 2 * q
  · rw [if_pos h, if_pos ((dvd_iff_isDivisorForm hp hq).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((dvd_iff_isDivisorForm hp hq).2 h'))]

/-- Closed form of the full scan on `p²q`. -/
theorem sumDivFrom_closed_form {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    sumDivFrom (p ^ 2 * q) 0 (p ^ 2 * q + 1) = (1 + p + p ^ 2) * (1 + q) := by
  rw [sumDivFrom_eq_sigma (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero),
    sigma_eq hp hq hpq]

/-- Boolean σ-checker. -/
def checkSigma (n s : ℕ) : Bool := sumDivFrom n 0 (n + 1) == s

/-- Soundness of `checkSigma`. -/
theorem checkSigma_sound {n s : ℕ} (hn : n ≠ 0) (h : checkSigma n s = true) : σ 1 n = s := by
  rw [← sumDivFrom_eq_sigma hn]
  exact beq_iff_eq.1 h

/-- Sample: `σ(12) = 28` (`12 = 2² · 3`), via the checker and the kernel. -/
theorem sigma_twelve : σ 1 12 = 28 :=
  checkSigma_sound (by norm_num) (by decide +kernel)

end PhiSigmaBox
