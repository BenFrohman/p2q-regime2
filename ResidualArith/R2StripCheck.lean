/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import ResidualArith.R2StripData
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic

/-!
# ResidualArith.R2StripCheck: the strip `p < r < p^{3/2}` is empty for `p ≤ 500`

The factorization table `L_facts_500` is certified with `norm_num` (standard
axioms only). Combined with `r2_sq_le_Lnat_lt_cube`:

* For every prime `p` with `5 ≤ p ≤ 500`, there is no prime `r` with
  `p < r`, `r² < p³` and `r² ∣ Lnat p`.
* The only prime pairs with `5 ≤ p ≤ 500`, `5 ≤ r`, `r ≠ p` and
  `r² ∣ Lnat p` are `(41, 7)`, `(139, 7)` and `(433, 7)`, with
  `L / r² = 1372, 54414, 1652964`.
* Consequently, for `5 ≤ p ≤ 500`, every prime `r ≠ p` with `r² ∣ Lnat p`
  has `r < p`.

The strip stays open for primes `p > 500`. This file does not claim a
search up to `r ≤ 10⁶`, and it does not close box `(7,9)`, R3, or
`ω(N) ≥ 4`.
-/

namespace ResidualArith

/-! ### Products of a factorization -/

/-- Product `∏ p^e` over a factorization list. -/
def powProd (facs : List (ℕ × ℕ)) : ℕ :=
  facs.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1

theorem foldl_powProd_mul (a : ℕ) (facs : List (ℕ × ℕ)) :
    facs.foldl (fun acc pe => acc * pe.1 ^ pe.2) a =
      a * facs.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1 := by
  induction facs generalizing a with
  | nil =>
    simp only [List.foldl, Nat.mul_one]
  | cons pe rest ih =>
    simp only [List.foldl, Nat.one_mul]
    calc
      List.foldl (fun acc pe => acc * pe.1 ^ pe.2) (a * pe.1 ^ pe.2) rest
          = (a * pe.1 ^ pe.2) * List.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1 rest :=
        ih _
      _ = a * (pe.1 ^ pe.2 * List.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1 rest) :=
        Nat.mul_assoc _ _ _
      _ = a * List.foldl (fun acc pe => acc * pe.1 ^ pe.2) (pe.1 ^ pe.2) rest := by
        rw [← ih]

theorem powProd_nil : powProd [] = 1 := rfl

theorem powProd_cons (p e : ℕ) (rest : List (ℕ × ℕ)) :
    powProd ((p, e) :: rest) = p ^ e * powProd rest := by
  unfold powProd
  simp only [List.foldl]
  rw [Nat.one_mul, foldl_powProd_mul]

theorem powProd_not_dvd {q : ℕ} (hq : q.Prime) :
    ∀ facs : List (ℕ × ℕ),
      (∀ pe ∈ facs, pe.1.Prime ∧ pe.1 ≠ q) → ¬ q ∣ powProd facs := by
  intro facs
  induction facs with
  | nil =>
    intro _ hd
    rw [powProd_nil] at hd
    exact hq.not_dvd_one hd
  | cons pe rest ih =>
    intro h hd
    rcases pe with ⟨p, e⟩
    rw [powProd_cons] at hd
    have hp : p.Prime := (h (p, e) List.mem_cons_self).1
    have hne : p ≠ q := (h (p, e) List.mem_cons_self).2
    have hrest : ∀ pe ∈ rest, pe.1.Prime ∧ pe.1 ≠ q := fun pe hpe =>
      h pe (List.mem_cons_of_mem _ hpe)
    rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h2
    · have : q ∣ p := hq.dvd_of_dvd_pow h1
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp this
      exact hne this.symm
    · exact ih hrest h2

theorem pow_two_dvd_of_mem {facs : List (ℕ × ℕ)} {r e : ℕ}
    (hmem : (r, e) ∈ facs) (he : 2 ≤ e) : r ^ 2 ∣ powProd facs := by
  induction facs with
  | nil => cases hmem
  | cons pe rest ih =>
    rcases pe with ⟨p, f⟩
    rw [powProd_cons]
    rcases List.mem_cons.mp hmem with hpe | hrest
    · cases hpe
      exact dvd_mul_of_dvd_left (pow_dvd_pow r he) _
    · exact dvd_mul_of_dvd_right (ih hrest) _

theorem mem_of_pow_two_dvd {facs : List (ℕ × ℕ)}
    (hprimes : ∀ pe ∈ facs, pe.1.Prime ∧ 1 ≤ pe.2)
    (hpair : facs.Pairwise (fun a b => a.1 < b.1))
    {r : ℕ} (hr : r.Prime) (hdvd : r ^ 2 ∣ powProd facs) :
    ∃ e, (r, e) ∈ facs ∧ 2 ≤ e := by
  induction facs with
  | nil =>
    rw [powProd_nil] at hdvd
    have : r ∣ 1 := dvd_trans (dvd_pow (dvd_refl r) (by omega : (2 : ℕ) ≠ 0)) hdvd
    exact (hr.not_dvd_one this).elim
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    rw [powProd_cons] at hdvd
    have hp : p.Prime := (hprimes (p, e) List.mem_cons_self).1
    have hpair' := List.pairwise_cons.mp hpair
    have hprimes' : ∀ pe ∈ rest, pe.1.Prime ∧ 1 ≤ pe.2 := fun pe hpe =>
      hprimes pe (List.mem_cons_of_mem _ hpe)
    have hr1 : r ∣ p ^ e * powProd rest :=
      dvd_trans (dvd_pow (dvd_refl r) (by omega : (2 : ℕ) ≠ 0)) hdvd
    rcases (Nat.Prime.dvd_mul hr).mp hr1 with hrp | hrrest
    · have : r ∣ p := hr.dvd_of_dvd_pow hrp
      have hrpeq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp this
      subst hrpeq
      refine ⟨e, List.mem_cons_self, ?_⟩
      have he1 : 1 ≤ e := (hprimes (r, e) List.mem_cons_self).2
      have hnot : ∀ pe ∈ rest, pe.1.Prime ∧ pe.1 ≠ r := by
        intro pe hpe
        exact ⟨(hprimes' pe hpe).1, ne_of_gt (hpair'.1 pe hpe)⟩
      have hnd : ¬ r ∣ powProd rest := powProd_not_dvd hr rest hnot
      by_contra hlt
      have heq : e = 1 := by omega
      subst heq
      have : r ∣ powProd rest := by
        have hpos : 0 < r := hr.pos
        have hr2 : r * r ∣ r * powProd rest := by
          rw [pow_two, pow_one] at hdvd
          exact hdvd
        exact Nat.dvd_of_mul_dvd_mul_left hpos hr2
      exact hnd this
    · have hne : r ≠ p := by
        intro heq
        subst heq
        have hnot : ∀ pe ∈ rest, pe.1.Prime ∧ pe.1 ≠ r := by
          intro pe hpe
          exact ⟨(hprimes' pe hpe).1, ne_of_gt (hpair'.1 pe hpe)⟩
        exact powProd_not_dvd hr rest hnot hrrest
      have hcop : Nat.Coprime (r ^ 2) (p ^ e) :=
        Nat.coprime_pow_primes 2 e hr hp hne
      have hrest : r ^ 2 ∣ powProd rest :=
        Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
      obtain ⟨e', hmem, he'⟩ := ih hprimes' hpair'.2 hrest
      exact ⟨e', List.mem_cons_of_mem _ hmem, he'⟩

/-- Square-dividing primes of a factorization (those with exponent `≥ 2`). -/
def squarePrimes (facs : List (ℕ × ℕ)) : List ℕ :=
  facs.filterMap (fun pe => if 2 ≤ pe.2 then some pe.1 else none)

theorem mem_squarePrimes_iff {facs : List (ℕ × ℕ)} {r : ℕ} :
    r ∈ squarePrimes facs ↔ ∃ e, (r, e) ∈ facs ∧ 2 ≤ e := by
  simp [squarePrimes, List.mem_filterMap]

/-- The certified factorization of `Lnat p`, or `[]` if `p` is not a table key. -/
def factsOf (p : ℕ) : List (ℕ × ℕ) :=
  (L_facts_500.find? (fun row => row.1 == p)).map (fun row => row.2) |>.getD []

set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Every prime `p` with `5 ≤ p ≤ 500` has a certified factorization of
`Lnat p` in `L_facts_500`, namely `factsOf p`. -/
theorem factsOf_mem {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h500 : p ≤ 500) :
    (p, factsOf p) ∈ L_facts_500 ∧
      powProd (factsOf p) = Lnat p ∧
        (∀ pe ∈ factsOf p, pe.1.Prime ∧ 1 ≤ pe.2) ∧
          (factsOf p).Pairwise (fun a b => a.1 < b.1) := by
  interval_cases p
  · have hf : factsOf 5 = [(2, 3), (11, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 7 = [(2, 1), (3, 1), (47, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 11 = [(2, 1), (599, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 13 = [(2, 5), (3, 2), (7, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 17 = [(2, 2), (1153, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 19 = [(2, 1), (3, 1), (23, 1), (47, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 23 = [(2, 1), (5813, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 29 = [(2, 4), (1471, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 31 = [(2, 1), (3, 2), (1601, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 37 = [(2, 3), (3, 1), (2053, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 41 = [(2, 2), (7, 5)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 43 = [(2, 1), (3, 1), (12941, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 47 = [(2, 1), (37, 1), (1373, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 53 = [(2, 3), (18257, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 59 = [(2, 1), (100943, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 61 = [(2, 4), (3, 1), (4651, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 67 = [(2, 1), (3, 2), (109, 1), (151, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 71 = [(2, 1), (11, 1), (43, 1), (373, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 73 = [(2, 2), (3, 1), (31973, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 79 = [(2, 1), (3, 1), (81131, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 83 = [(2, 1), (7, 1), (157, 1), (257, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 89 = [(2, 2), (174259, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 97 = [(2, 2), (3, 1), (7, 1), (10753, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 101 = [(2, 3), (47, 1), (2713, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 103 = [(2, 1), (3, 3), (29, 1), (691, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 107 = [(2, 1), (606791, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 109 = [(2, 6), (3, 1), (41, 1), (163, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 113 = [(2, 2), (47, 1), (7607, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 127 = [(2, 1), (3, 1), (338707, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 131 = [(2, 1), (229, 1), (4871, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 137 = [(2, 2), (11, 1), (58013, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 139 = [(2, 1), (3, 2), (7, 2), (3023, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 149 = [(2, 3), (410717, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 151 = [(2, 1), (3, 1), (41, 1), (13903, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 157 = [(2, 4), (3, 5), (23, 1), (43, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 163 = [(2, 1), (3, 1), (47, 1), (15263, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 167 = [(2, 1), (7, 1), (330683, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 173 = [(2, 7), (131, 1), (307, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 179 = [(2, 1), (2851643, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 181 = [(2, 3), (3, 1), (7, 1), (11, 1), (3191, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 191 = [(2, 1), (41, 1), (137, 1), (617, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 193 = [(2, 2), (3, 2), (257, 1), (773, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 197 = [(2, 3), (950819, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 199 = [(2, 1), (3, 1), (1306831, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 211 = [(2, 1), (3, 3), (173137, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 223 = [(2, 1), (3, 1), (7, 1), (262853, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 227 = [(2, 1), (149, 1), (39079, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 229 = [(2, 3), (3, 2), (166063, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 233 = [(2, 2), (41, 1), (61, 1), (1259, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 239 = [(2, 1), (257, 1), (26449, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 241 = [(2, 2), (3, 1), (1161619, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 251 = [(2, 1), (7, 1), (1125017, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 257 = [(2, 2), (47, 1), (89939, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 263 = [(2, 1), (9061133, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 269 = [(2, 5), (11, 1), (37, 1), (1489, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 271 = [(2, 1), (3, 1), (3304843, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 277 = [(2, 3), (3, 1), (29, 1), (30427, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 281 = [(2, 2), (313, 1), (17659, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 283 = [(2, 1), (3, 2), (1031, 1), (1217, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 293 = [(2, 3), (7, 1), (447641, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 307 = [(2, 1), (3, 1), (7, 1), (686671, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 311 = [(2, 1), (14991749, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 313 = [(2, 2), (3, 1), (11, 1), (231563, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 317 = [(2, 4), (251, 1), (7907, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 331 = [(2, 1), (3, 1), (317, 1), (19009, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 337 = [(2, 2), (3, 2), (811, 1), (1307, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 347 = [(2, 1), (20830751, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 349 = [(2, 4), (3, 1), (7, 1), (126151, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 353 = [(2, 2), (1117, 1), (9817, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 359 = [(2, 1), (1471, 1), (15683, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 367 = [(2, 1), (3, 1), (137, 1), (59971, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 373 = [(2, 3), (3, 3), (239611, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 379 = [(2, 1), (3, 1), (11, 1), (822671, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 383 = [(2, 1), (47, 1), (596119, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 389 = [(2, 3), (653, 1), (11239, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 397 = [(2, 5), (3, 1), (41, 1), (101, 1), (157, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 401 = [(2, 2), (11, 1), (157, 1), (9311, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 409 = [(2, 2), (3, 2), (1895851, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 419 = [(2, 1), (7, 1), (541, 1), (9689, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 421 = [(2, 3), (3, 1), (173, 1), (17929, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 431 = [(2, 1), (4373, 1), (9133, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 433 = [(2, 2), (3, 1), (7, 2), (23, 1), (53, 1), (113, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 439 = [(2, 1), (3, 1), (14068631, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 443 = [(2, 1), (43371023, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 449 = [(2, 2), (22579309, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 457 = [(2, 2), (3, 1), (79, 1), (100459, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 461 = [(2, 5), (7, 1), (436427, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · have hf : factsOf 463 = [(2, 1), (3, 2), (191, 1), (28807, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 467 = [(2, 1), (11, 1), (4619521, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 479 = [(2, 1), (23, 1), (41, 1), (58151, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 487 = [(2, 1), (3, 1), (19210687, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 491 = [(2, 1), (37, 1), (1596347, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 499 = [(2, 1), (3, 2), (6889027, 1)] := rfl
    rw [hf]
    constructor
    · simp [L_facts_500]
    constructor
    · unfold Lnat powProd; simp only [List.foldl]; norm_num
    constructor
    · intro pe hpe
      simp [List.mem_cons, List.not_mem_nil] at hpe
      rcases hpe with h | h | h <;> cases h <;> norm_num
    · simp [List.pairwise_cons, List.Pairwise.nil]; try norm_num
  · norm_num at hp
/-- The only prime pairs with `5 ≤ p ≤ 500`, `5 ≤ r`, `r ≠ p` and
`r² ∣ Lnat p` are `(41, 7)`, `(139, 7)` and `(433, 7)`. -/
theorem r2_hits_p_le_500 {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime)
    (h5 : 5 ≤ p) (h500 : p ≤ 500)
    (hr5 : 5 ≤ r) (hne : r ≠ p)
    (hdvd : r ^ 2 ∣ Lnat p) :
    (p = 41 ∧ r = 7) ∨ (p = 139 ∧ r = 7) ∨ (p = 433 ∧ r = 7) := by
  have hcert := factsOf_mem hp h5 h500
  have hdvd' : r ^ 2 ∣ powProd (factsOf p) := by simpa [hcert.2.1] using hdvd
  obtain ⟨e, hmem, he⟩ := mem_of_pow_two_dvd hcert.2.2.1 hcert.2.2.2 hr hdvd'
  have hsq : r ∈ squarePrimes (factsOf p) := mem_squarePrimes_iff.2 ⟨e, hmem, he⟩
  interval_cases p
  · have hf : factsOf 5 = [(2, 3), (11, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 7 = [(2, 1), (3, 1), (47, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 11 = [(2, 1), (599, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 13 = [(2, 5), (3, 2), (7, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 17 = [(2, 2), (1153, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 19 = [(2, 1), (3, 1), (23, 1), (47, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 23 = [(2, 1), (5813, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 29 = [(2, 4), (1471, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 31 = [(2, 1), (3, 2), (1601, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 37 = [(2, 3), (3, 1), (2053, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 41 = [(2, 2), (7, 5)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 43 = [(2, 1), (3, 1), (12941, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 47 = [(2, 1), (37, 1), (1373, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 53 = [(2, 3), (18257, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 59 = [(2, 1), (100943, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 61 = [(2, 4), (3, 1), (4651, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 67 = [(2, 1), (3, 2), (109, 1), (151, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 71 = [(2, 1), (11, 1), (43, 1), (373, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 73 = [(2, 2), (3, 1), (31973, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 79 = [(2, 1), (3, 1), (81131, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 83 = [(2, 1), (7, 1), (157, 1), (257, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 89 = [(2, 2), (174259, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 97 = [(2, 2), (3, 1), (7, 1), (10753, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 101 = [(2, 3), (47, 1), (2713, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 103 = [(2, 1), (3, 3), (29, 1), (691, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 107 = [(2, 1), (606791, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 109 = [(2, 6), (3, 1), (41, 1), (163, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 113 = [(2, 2), (47, 1), (7607, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 127 = [(2, 1), (3, 1), (338707, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 131 = [(2, 1), (229, 1), (4871, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 137 = [(2, 2), (11, 1), (58013, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 139 = [(2, 1), (3, 2), (7, 2), (3023, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 149 = [(2, 3), (410717, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 151 = [(2, 1), (3, 1), (41, 1), (13903, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 157 = [(2, 4), (3, 5), (23, 1), (43, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 163 = [(2, 1), (3, 1), (47, 1), (15263, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 167 = [(2, 1), (7, 1), (330683, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 173 = [(2, 7), (131, 1), (307, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 179 = [(2, 1), (2851643, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 181 = [(2, 3), (3, 1), (7, 1), (11, 1), (3191, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 191 = [(2, 1), (41, 1), (137, 1), (617, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 193 = [(2, 2), (3, 2), (257, 1), (773, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 197 = [(2, 3), (950819, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 199 = [(2, 1), (3, 1), (1306831, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 211 = [(2, 1), (3, 3), (173137, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 223 = [(2, 1), (3, 1), (7, 1), (262853, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 227 = [(2, 1), (149, 1), (39079, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 229 = [(2, 3), (3, 2), (166063, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 233 = [(2, 2), (41, 1), (61, 1), (1259, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 239 = [(2, 1), (257, 1), (26449, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 241 = [(2, 2), (3, 1), (1161619, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 251 = [(2, 1), (7, 1), (1125017, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 257 = [(2, 2), (47, 1), (89939, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 263 = [(2, 1), (9061133, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 269 = [(2, 5), (11, 1), (37, 1), (1489, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 271 = [(2, 1), (3, 1), (3304843, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 277 = [(2, 3), (3, 1), (29, 1), (30427, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 281 = [(2, 2), (313, 1), (17659, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 283 = [(2, 1), (3, 2), (1031, 1), (1217, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 293 = [(2, 3), (7, 1), (447641, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 307 = [(2, 1), (3, 1), (7, 1), (686671, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 311 = [(2, 1), (14991749, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 313 = [(2, 2), (3, 1), (11, 1), (231563, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 317 = [(2, 4), (251, 1), (7907, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 331 = [(2, 1), (3, 1), (317, 1), (19009, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 337 = [(2, 2), (3, 2), (811, 1), (1307, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 347 = [(2, 1), (20830751, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 349 = [(2, 4), (3, 1), (7, 1), (126151, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 353 = [(2, 2), (1117, 1), (9817, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 359 = [(2, 1), (1471, 1), (15683, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 367 = [(2, 1), (3, 1), (137, 1), (59971, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 373 = [(2, 3), (3, 3), (239611, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 379 = [(2, 1), (3, 1), (11, 1), (822671, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 383 = [(2, 1), (47, 1), (596119, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 389 = [(2, 3), (653, 1), (11239, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 397 = [(2, 5), (3, 1), (41, 1), (101, 1), (157, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 401 = [(2, 2), (11, 1), (157, 1), (9311, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 409 = [(2, 2), (3, 2), (1895851, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 419 = [(2, 1), (7, 1), (541, 1), (9689, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 421 = [(2, 3), (3, 1), (173, 1), (17929, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 431 = [(2, 1), (4373, 1), (9133, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 433 = [(2, 2), (3, 1), (7, 2), (23, 1), (53, 1), (113, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 439 = [(2, 1), (3, 1), (14068631, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 443 = [(2, 1), (43371023, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 449 = [(2, 2), (22579309, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 457 = [(2, 2), (3, 1), (79, 1), (100459, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 461 = [(2, 5), (7, 1), (436427, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · have hf : factsOf 463 = [(2, 1), (3, 2), (191, 1), (28807, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 467 = [(2, 1), (11, 1), (4619521, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 479 = [(2, 1), (23, 1), (41, 1), (58151, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 487 = [(2, 1), (3, 1), (19210687, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 491 = [(2, 1), (37, 1), (1596347, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have hf : factsOf 499 = [(2, 1), (3, 2), (6889027, 1)] := rfl; rw [hf] at hsq; simp [squarePrimes] at hsq; try omega
  · norm_num at hp
set_option maxHeartbeats 400000
set_option maxRecDepth 512

theorem r2_hit_quotients :
    Lnat 41 = 67228 ∧ Lnat 41 / 7 ^ 2 = 1372 ∧
    Lnat 139 = 2666286 ∧ Lnat 139 / 7 ^ 2 = 54414 ∧
    Lnat 433 = 80995236 ∧ Lnat 433 / 7 ^ 2 = 1652964 := by
  unfold Lnat
  norm_num

/-- For every prime `p` with `5 ≤ p ≤ 500`, there is no prime `r` with
`p < r`, `r² < p³` and `r² ∣ Lnat p`. -/
theorem r2_strip_empty_p_le_500 {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime)
    (h5 : 5 ≤ p) (h500 : p ≤ 500)
    (hpr : p < r) (_hrt : r ^ 2 < p ^ 3)
    (hdvd : r ^ 2 ∣ Lnat p) : False := by
  have hr5 : 5 ≤ r := le_trans h5 (le_of_lt hpr)
  have hne : r ≠ p := ne_of_gt hpr
  have hhit := r2_hits_p_le_500 hp hr h5 h500 hr5 hne hdvd
  rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- For `5 ≤ p ≤ 500`, every prime `r ≠ p` with `r² ∣ Lnat p` has `r < p`.
This uses the divisibility bound `r² < p³` and the emptiness of the strip. -/
theorem r2_dvd_le_500_implies_r_lt_p {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime)
    (h5 : 5 ≤ p) (h500 : p ≤ 500)
    (hne : r ≠ p) (hdvd : r ^ 2 ∣ Lnat p) : r < p := by
  have hp3 : 3 ≤ p := le_trans (by omega) h5
  have hbound := r2_sq_le_Lnat_lt_cube hp3 hdvd
  rcases lt_trichotomy r p with hlt | heq | hgt
  · exact hlt
  · exact (hne heq).elim
  · exact (r2_strip_empty_p_le_500 hp hr h5 h500 hgt hbound.2.2 hdvd).elim

end ResidualArith
