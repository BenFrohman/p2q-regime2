/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import PhiSigmaBox.Formalized
import PhiSigmaBox.RealBoxDefs

/-!
# PhiSigmaBox.RealBox: soundness of the real Regime 2 box search

`BoxEmpty p k` (in `PhiSigmaBox/Formalized.lean`) does **not** require `N = p²q + 12` to be
square-free. This file proves that a kernel certificate `dfs c fuel k 2 1 1 1 = true`
(`PhiSigmaBox/RealBoxDefs.lean`) implies `BoxEmpty 7 k` (for `c = c7`) or `BoxEmpty 71 k`
(for `c = c71`).

* If `r² ∣ N` for a prime `r`, then `r ∣ φ(N)`, and `p φ(N) + L(p) = (p - 1) N` gives
  `r ∣ L(p)` (`dvd_pC_of_sq_dvd`). If `r³ ∣ N`, then `r² ∣ L(p)` (`sq_dvd_pC_of_cube_dvd`),
  impossible since `L(7) = 282` and `L(71) = 352858` are square-free.
* So `N = ∏ rᵉ` with `e ∈ {1, 2}` and `e = 2 → r ∣ L(p)` (`good_of_final`), and the search
  `dfs` covers every such factorization with `ω(N) = k` prime factors (`dfs_sound`).
-/

namespace PhiSigmaBox.Real

open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

/-- `rᵉ` (`b = true` means `e = 2`). -/
def pw (x : ℕ × Bool) : ℕ := if x.2 then x.1 * x.1 else x.1
/-- `σ(rᵉ)`. -/
def sg (x : ℕ × Bool) : ℕ := if x.2 then 1 + x.1 + x.1 * x.1 else x.1 + 1
/-- `φ(rᵉ)`. -/
def ph (x : ℕ × Bool) : ℕ := if x.2 then x.1 * (x.1 - 1) else x.1 - 1

/-- The exact equations for `N = A`, `σ(N) = S`, `φ(N) = P`. -/
def Final (c : Cst) (A S P : ℕ) : Prop :=
  c.sA * S = c.sB * A + c.sC ∧ c.pA * P + c.pC = c.pB * A ∧ c.A0 ≤ A

theorem finalB_eq_true_iff (c : Cst) (A S P : ℕ) : finalB c A S P = true ↔ Final c A S P := by
  simp [finalB, Final, and_assoc]

/-- The facts about the constants that the soundness proof uses. -/
structure Valid (c : Cst) : Prop where
  sC_pos : 0 < c.sC
  prod_gt : ∀ A S P, Final c A S P → c.w * (A * A) < c.u * S * P

/-- Admissible lists: `m` prime powers, primes strictly increasing and `≥ lo`,
exponent `2` only for primes in `c.sq`. -/
def Adm (c : Cst) (m lo : ℕ) (L : List (ℕ × Bool)) : Prop :=
  L.length = m ∧ (L.map Prod.fst).Pairwise (· < ·) ∧
    ∀ x ∈ L, lo ≤ x.1 ∧ x.1.Prime ∧ (x.2 = true → x.1 ∈ c.sq)

/-- The list `L` completes the prefix `(A, S, P)` to a solution. -/
def Good (c : Cst) (A S P : ℕ) (L : List (ℕ × Bool)) : Prop :=
  Final c (A * (L.map pw).prod) (S * (L.map sg).prod) (P * (L.map ph).prod)

theorem sg_ph_le (x : ℕ × Bool) : sg x * ph x ≤ pw x * pw x := by
  obtain ⟨r, b⟩ := x
  rcases r with _ | s
  · cases b <;> simp [sg, ph, pw]
  · cases b
    · simp only [sg, ph, pw, Bool.false_eq_true, if_false, Nat.add_sub_cancel]
      nlinarith
    · simp only [sg, ph, pw, if_true, Nat.add_sub_cancel]
      nlinarith

theorem prod_sg_ph_le : ∀ L : List (ℕ × Bool),
    (L.map sg).prod * (L.map ph).prod ≤ (L.map pw).prod * (L.map pw).prod
  | [] => by simp
  | x :: L => by
    have ih := prod_sg_ph_le L
    have hx := sg_ph_le x
    simp only [List.map_cons, List.prod_cons]
    calc sg x * (L.map sg).prod * (ph x * (L.map ph).prod)
        = (sg x * ph x) * ((L.map sg).prod * (L.map ph).prod) := by ring
      _ ≤ (pw x * pw x) * ((L.map pw).prod * (L.map pw).prod) := Nat.mul_le_mul hx ih
      _ = pw x * (L.map pw).prod * (pw x * (L.map pw).prod) := by ring

theorem pw_lt_sg (x : ℕ × Bool) : pw x < sg x := by
  obtain ⟨r, b⟩ := x
  cases b <;> simp [pw, sg]

theorem prod_pw_le_sg : ∀ L : List (ℕ × Bool), (L.map pw).prod ≤ (L.map sg).prod
  | [] => le_rfl
  | x :: L => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (pw_lt_sg x).le (prod_pw_le_sg L)

theorem prod_sg_pos : ∀ L : List (ℕ × Bool), 0 < (L.map sg).prod
  | [] => by simp
  | x :: L => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) (pw_lt_sg x)) (prod_sg_pos L)

theorem prod_pw_lt_sg (x : ℕ × Bool) (L : List (ℕ × Bool)) :
    ((x :: L).map pw).prod < ((x :: L).map sg).prod := by
  simp only [List.map_cons, List.prod_cons]
  calc pw x * (L.map pw).prod ≤ pw x * (L.map sg).prod :=
        Nat.mul_le_mul_left _ (prod_pw_le_sg L)
    _ < sg x * (L.map sg).prod := Nat.mul_lt_mul_of_pos_right (pw_lt_sg x) (prod_sg_pos L)

theorem pow_le_prod_pw (r : ℕ) : ∀ L : List (ℕ × Bool), (∀ x ∈ L, r ≤ x.1) →
    r ^ L.length ≤ (L.map pw).prod
  | [], _ => by simp
  | x :: L, h => by
    have hx : r ≤ pw x := by
      have := h x (by simp)
      obtain ⟨a, b⟩ := x
      cases b
      · simpa [pw] using this
      · simp only [pw, if_true]; exact le_trans this (Nat.le_mul_self a)
    have ih := pow_le_prod_pw r L (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
    calc r ^ L.length * r = r * r ^ L.length := by ring
      _ ≤ pw x * (L.map pw).prod := Nat.mul_le_mul hx ih

/-- Abundancy ceiling `(1 + 1/r)^m` when every exponent is `1`. -/
theorem stop_prod_one (r : ℕ) : ∀ L : List (ℕ × Bool), (∀ x ∈ L, r ≤ x.1 ∧ x.2 = false) →
    (L.map sg).prod * r ^ L.length ≤ (r + 1) ^ L.length * (L.map pw).prod
  | [], _ => by simp
  | x :: L, h => by
    obtain ⟨hx, hb⟩ := h x (by simp)
    have ih := stop_prod_one r L (fun y hy => h y (by simp [hy]))
    have hx' : sg x * r ≤ (r + 1) * pw x := by
      obtain ⟨a, b⟩ := x
      simp only at hb; subst hb
      simp only [sg, pw, Bool.false_eq_true, if_false]
      simp only at hx
      nlinarith
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc sg x * (L.map sg).prod * (r ^ L.length * r)
        = (sg x * r) * ((L.map sg).prod * r ^ L.length) := by ring
      _ ≤ ((r + 1) * pw x) * ((r + 1) ^ L.length * (L.map pw).prod) := Nat.mul_le_mul hx' ih
      _ = (r + 1) ^ L.length * (r + 1) * (pw x * (L.map pw).prod) := by ring

/-- Abundancy ceiling `(r/(r-1))^m` for exponents `1` or `2`. -/
theorem stop_prod_two (r : ℕ) : ∀ L : List (ℕ × Bool), (∀ x ∈ L, r ≤ x.1) →
    (L.map sg).prod * (r - 1) ^ L.length ≤ r ^ L.length * (L.map pw).prod
  | [], _ => by simp
  | x :: L, h => by
    have hx := h x (by simp)
    have ih := stop_prod_two r L (fun y hy => h y (by simp [hy]))
    have hx' : sg x * (r - 1) ≤ r * pw x := by
      obtain ⟨a, b⟩ := x
      simp only at hx
      rcases r with _ | t
      · simp
      · simp only [Nat.add_sub_cancel]
        cases b
        · simp only [sg, pw, Bool.false_eq_true, if_false]
          nlinarith
        · simp only [sg, pw, if_true]
          nlinarith [Nat.mul_le_mul_left a hx]
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc sg x * (L.map sg).prod * ((r - 1) ^ L.length * (r - 1))
        = (sg x * (r - 1)) * ((L.map sg).prod * (r - 1) ^ L.length) := by ring
      _ ≤ (r * pw x) * (r ^ L.length * (L.map pw).prod) := Nat.mul_le_mul hx' ih
      _ = r ^ L.length * r * (pw x * (L.map pw).prod) := by ring

theorem primeOK_of_prime (c : Cst) {n : ℕ} (hn : n.Prime) : primeOK c n = true := by
  unfold primeOK
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hn.two_le, fun d _ => ?_⟩
  by_cases hd : d < 2
  · simp [hd]
  · by_cases hmod : n % d = 0
    · rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero hmod) with h | h
      · omega
      · simp [h]
    · simp [hmod]

theorem pfx_sound {c : Cst} (hc : Valid c) {A S P : ℕ} (h : pfxB c A S P = true)
    (L : List (ℕ × Bool)) : ¬ Good c A S P L := by
  intro hG
  simp only [pfxB, decide_eq_true_eq] at h
  have h1 := hc.prod_gt _ _ _ hG
  have h2 := prod_sg_ph_le L
  set X := (L.map pw).prod
  set Y := (L.map sg).prod
  set Z := (L.map ph).prod
  have h3 : c.u * (S * Y) * (P * Z) ≤ c.w * (A * X * (A * X)) := by
    calc c.u * (S * Y) * (P * Z) = (c.u * S * P) * (Y * Z) := by ring
      _ ≤ (c.w * (A * A)) * (X * X) := Nat.mul_le_mul h h2
      _ = c.w * (A * X * (A * X)) := by ring
  omega

theorem stop_sound {c : Cst} (hc : Valid c) {m A S r : ℕ} (h : stopB c (m + 1) A S r = true)
    (P : ℕ) (L : List (ℕ × Bool)) (hL : Adm c (m + 1) r L) : ¬ Good c A S P L := by
  intro hG
  obtain ⟨hlen, -, hmem⟩ := hL
  have hge : ∀ x ∈ L, r ≤ x.1 := fun x hx => (hmem x hx).1
  have heq := hG.1
  set X := (L.map pw).prod
  set Y := (L.map sg).prod
  have hC := hc.sC_pos
  simp only [stopB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with (⟨⟨hr0, hsq⟩, hst⟩ | ⟨hr2, hst⟩) | ⟨hlt, hst⟩
  · have hone : ∀ x ∈ L, r ≤ x.1 ∧ x.2 = false := by
      intro x hx
      refine ⟨hge x hx, ?_⟩
      cases hb : x.2
      · rfl
      · have := hsq x.1 ((hmem x hx).2.2 hb)
        have := hge x hx
        omega
    have h2 := stop_prod_one r L hone
    rw [hlen] at h2
    have hpos : 0 < r ^ (m + 1) := Nat.pow_pos hr0
    have : c.sA * (S * Y) * r ^ (m + 1) ≤ c.sB * (A * X) * r ^ (m + 1) := by
      calc c.sA * (S * Y) * r ^ (m + 1) = c.sA * S * (Y * r ^ (m + 1)) := by ring
        _ ≤ c.sA * S * ((r + 1) ^ (m + 1) * X) := Nat.mul_le_mul_left _ h2
        _ = (c.sA * S * (r + 1) ^ (m + 1)) * X := by ring
        _ ≤ (c.sB * A * r ^ (m + 1)) * X := Nat.mul_le_mul_right _ hst
        _ = c.sB * (A * X) * r ^ (m + 1) := by ring
    have h3 := Nat.le_of_mul_le_mul_right this hpos
    omega
  · have h2 := stop_prod_two r L hge
    rw [hlen] at h2
    have hpos : 0 < (r - 1) ^ (m + 1) := Nat.pow_pos (by omega)
    have : c.sA * (S * Y) * (r - 1) ^ (m + 1) ≤ c.sB * (A * X) * (r - 1) ^ (m + 1) := by
      calc c.sA * (S * Y) * (r - 1) ^ (m + 1) = c.sA * S * (Y * (r - 1) ^ (m + 1)) := by ring
        _ ≤ c.sA * S * (r ^ (m + 1) * X) := Nat.mul_le_mul_left _ h2
        _ = (c.sA * S * r ^ (m + 1)) * X := by ring
        _ ≤ (c.sB * A * (r - 1) ^ (m + 1)) * X := Nat.mul_le_mul_right _ hst
        _ = c.sB * (A * X) * (r - 1) ^ (m + 1) := by ring
    have h3 := Nat.le_of_mul_le_mul_right this hpos
    omega
  · obtain ⟨x, L', rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp at hlen
      | cons x L' => exact ⟨x, L', rfl⟩
    have hXY : X < Y := prod_pw_lt_sg x L'
    have hrX : r ^ (m + 1) ≤ X := by
      have := pow_le_prod_pw r _ hge
      rwa [hlen] at this
    have e1 : c.sA * (S * Y) = (c.sA * S) * Y := by ring
    have e2 : c.sB * (A * X) = (c.sB * A) * X := by ring
    rw [e1, e2] at heq
    have h4 : (c.sA * S) * (X + 1) ≤ (c.sA * S) * Y := Nat.mul_le_mul_left _ hXY
    have h5 : (c.sA * S - c.sB * A) * r ^ (m + 1) ≤ (c.sA * S - c.sB * A) * X :=
      Nat.mul_le_mul_left _ hrX
    have h6 : (c.sA * S - c.sB * A) * X + c.sB * A * X = c.sA * S * X := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
    have h7 : c.sA * S * (X + 1) = c.sA * S * X + c.sA * S := by ring
    omega

theorem leaf1_sound {c : Cst} {lo A S P x : ℕ} (h : leaf1B c lo A S P = true) (hx : lo ≤ x)
    (hF : Final c (A * x) (S * (x + 1)) (P * (x - 1))) : False := by
  have hfin : finalB c (A * x) (S * (x + 1)) (P * (x - 1)) = true :=
    (finalB_eq_true_iff _ _ _ _).2 hF
  have e : c.sA * S * x + c.sA * S = c.sB * A * x + c.sC := by
    have := hF.1
    calc c.sA * S * x + c.sA * S = c.sA * (S * (x + 1)) := by ring
      _ = c.sB * (A * x) + c.sC := this
      _ = c.sB * A * x + c.sC := by ring
  unfold leaf1B at h
  split_ifs at h with h1 h2
  · have hm : c.sB * A * x ≤ c.sA * S * x := Nat.mul_le_mul_right _ h1.le
    have hs : (c.sA * S - c.sB * A) * x = c.sC - c.sA * S := by
      rw [Nat.sub_mul]; omega
    have hq : (c.sC - c.sA * S) / (c.sA * S - c.sB * A) = x := by
      rw [← hs]; exact Nat.mul_div_cancel_left x (by omega)
    have hn : ¬ c.sC < c.sA * S := by omega
    rw [hq] at h
    simp [hn, hfin, show ¬ x < lo by omega] at h
  · have hm : c.sA * S * x ≤ c.sB * A * x := Nat.mul_le_mul_right _ h2.le
    have hs : (c.sB * A - c.sA * S) * x = c.sA * S - c.sC := by
      rw [Nat.sub_mul]; omega
    have hq : (c.sA * S - c.sC) / (c.sB * A - c.sA * S) = x := by
      rw [← hs]; exact Nat.mul_div_cancel_left x (by omega)
    have hn : ¬ c.sA * S < c.sC := by omega
    rw [hq] at h
    simp [hn, hfin, show ¬ x < lo by omega] at h

theorem loopB_sound {c : Cst} {child stop : ℕ → Bool} {m : ℕ} {G : List (ℕ × Bool) → Prop}
    (hstop : ∀ r, stop r = true → ∀ L, Adm c (m + 1) r L → ¬ G L)
    (hchild : ∀ r, child r = true → ∀ (b : Bool) (L : List (ℕ × Bool)), Adm c m (r + 1) L →
      r.Prime → (b = true → r ∈ c.sq) → ¬ G ((r, b) :: L)) :
    ∀ fuel r, loopB child stop r fuel = true → ∀ L, Adm c (m + 1) r L → ¬ G L := by
  intro fuel
  induction fuel with
  | zero => intro r h; simp [loopB] at h
  | succ n ih =>
    intro r h L hL
    simp only [loopB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hc, hl⟩
    · exact hstop r h L hL
    · obtain ⟨hlen, hpw, hmem⟩ := hL
      match L, hlen, hpw, hmem with
      | [], hlen, _, _ => simp at hlen
      | x :: L', hlen, hpw, hmem =>
        obtain ⟨hxr, hxp, hxs⟩ := hmem x (by simp)
        rw [List.map_cons, List.pairwise_cons] at hpw
        have hlt : ∀ y ∈ L', x.1 < y.1 := fun y hy => hpw.1 y.1 (List.mem_map_of_mem hy)
        rcases Nat.eq_or_lt_of_le hxr with hxr | hxr
        · obtain ⟨a, b⟩ := x
          simp only at hxr hxp hxs hlt
          subst hxr
          refine hchild _ hc b L' ⟨by simpa using hlen, hpw.2, ?_⟩ hxp hxs
          intro y hy
          exact ⟨hlt y hy, (hmem y (by simp [hy])).2⟩
        · refine ih (r + 1) hl (x :: L') ⟨hlen, ?_, ?_⟩
          · rw [List.map_cons, List.pairwise_cons]; exact hpw
          · intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · exact ⟨hxr, hxp, hxs⟩
            · have := hlt y hy
              exact ⟨by omega, (hmem y (by simp [hy])).2⟩

/-- **Soundness of the search.** -/
theorem dfs_sound {c : Cst} (hc : Valid c) (fuel : ℕ) : ∀ m lo A S P,
    dfs c fuel m lo A S P = true → ∀ L, Adm c m lo L → ¬ Good c A S P L := by
  intro m
  induction m with
  | zero =>
    intro lo A S P h L hL hG
    obtain ⟨hlen, -, -⟩ := hL
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    simp only [dfs, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact pfx_sound hc h [] hG
    · have hf : finalB c A S P = true := (finalB_eq_true_iff _ _ _ _).2 (by simpa [Good] using hG)
      rw [hf] at h; exact Bool.noConfusion h
  | succ m ih =>
    intro lo A S P h L hL hG
    simp only [dfs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | ⟨⟨hm0, h1⟩, h2⟩) | h
    · exact pfx_sound hc h L hG
    · subst hm0
      obtain ⟨hlen, -, hmem⟩ := hL
      obtain ⟨x, rfl⟩ : ∃ x, L = [x] := List.length_eq_one_iff.1 hlen
      obtain ⟨hxlo, -, hxs⟩ := hmem x (by simp)
      obtain ⟨a, b⟩ := x
      cases b
      · exact leaf1_sound h1 hxlo (by simpa [Good, pw, sg, ph] using hG)
      · have ha := hxs rfl
        simp only [leaf2B, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at h2
        rcases h2 a ha with h3 | h3
        · simp only at hxlo; omega
        · have hf : finalB c (A * (a * a)) (S * (1 + a + a * a)) (P * (a * (a - 1))) = true :=
            (finalB_eq_true_iff _ _ _ _).2 (by simpa [Good, pw, sg, ph] using hG)
          rw [hf] at h3; exact Bool.noConfusion h3
    · refine loopB_sound (G := Good c A S P) (fun r hr L hL => stop_sound hc hr P L hL) ?_
        fuel lo h L hL hG
      intro r hc' b L hL hr hb hG'
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hc'
      rcases hc' with hp | ⟨hd1, hd2⟩
      · rw [primeOK_of_prime c hr] at hp; exact Bool.noConfusion hp
      · cases b
        · refine ih (r + 1) (A * r) (S * (r + 1)) (P * (r - 1)) hd1 L hL ?_
          unfold Good at hG' ⊢
          simpa only [List.map_cons, List.prod_cons, pw, sg, ph, Bool.false_eq_true, if_false,
            ← mul_assoc] using hG'
        · rcases hd2 with hn | hd2
          · have : (c.sq.any fun s => s == r) = true :=
              List.any_eq_true.2 ⟨r, hb rfl, beq_self_eq_true r⟩
            rw [this] at hn; exact Bool.noConfusion hn
          · refine ih (r + 1) (A * (r * r)) (S * (1 + r + r * r)) (P * (r * (r - 1))) hd2 L hL ?_
            unfold Good at hG' ⊢
            simpa only [List.map_cons, List.prod_cons, pw, sg, ph, if_true, ← mul_assoc]
              using hG'

/-! ### From a point of the box to an admissible list -/

theorem dvd_pC_of_sq_dvd {c : Cst} {N r : ℕ} (hF : c.pA * φ N + c.pC = c.pB * N)
    (hr : r.Prime) (h : r ^ 2 ∣ N) : r ∣ c.pC := by
  have hrN : r ∣ N := dvd_trans (dvd_pow_self r two_ne_zero) h
  obtain ⟨M, rfl⟩ := hrN
  have hM : r ∣ M := by
    rw [pow_two] at h
    exact Nat.dvd_of_mul_dvd_mul_left hr.pos h
  have hφ : r ∣ φ (r * M) := by
    rw [Nat.totient_mul_of_prime_of_dvd hr hM]; exact dvd_mul_right _ _
  have h1 : r ∣ c.pA * φ (r * M) + c.pC := by
    rw [hF]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hφ _)).1 h1

theorem sq_dvd_pC_of_cube_dvd {c : Cst} {N r : ℕ} (hF : c.pA * φ N + c.pC = c.pB * N)
    (hr : r.Prime) (h : r ^ 3 ∣ N) : r ^ 2 ∣ c.pC := by
  obtain ⟨K, rfl⟩ := h
  have hφ : r ^ 2 ∣ φ (r ^ 3 * K) := by
    have e : r ^ 3 * K = r * (r * (r * K)) := by ring
    rw [e, Nat.totient_mul_of_prime_of_dvd hr (dvd_mul_right r (r * K)),
      Nat.totient_mul_of_prime_of_dvd hr (dvd_mul_right r K)]
    exact ⟨φ (r * K), by ring⟩
  have h1 : r ^ 2 ∣ c.pA * φ (r ^ 3 * K) + c.pC := by
    rw [hF]; exact dvd_mul_of_dvd_right ⟨r * K, by ring⟩ _
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hφ _)).1 h1

/-- `∏` over `Finset.sort` equals the `Finset.prod`. -/
theorem sort_map_prod (T : Finset ℕ) (f : ℕ → ℕ) :
    ((T.sort (· ≤ ·)).map f).prod = ∏ x ∈ T, f x := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq T (· ≤ ·), Multiset.map_coe,
    Multiset.prod_coe]

theorem good_of_final {c : Cst} {N : ℕ} (hN0 : N ≠ 0) (hF : Final c N (σ 1 N) (φ N))
    (hsq : ∀ r, r.Prime → r ^ 2 ∣ N → r ∈ c.sq) (hcube : ∀ r, r.Prime → ¬ r ^ 3 ∣ N) :
    ∃ L, Adm c N.primeFactors.card 2 L ∧ Good c 1 1 1 L := by
  set T := N.primeFactors with hT
  let e : ℕ → ℕ × Bool := fun r => (r, decide (2 ≤ N.factorization r))
  have hfac : ∀ r ∈ T, N.factorization r = 1 ∨ N.factorization r = 2 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h1 : 1 ≤ N.factorization r :=
      (hrp.dvd_iff_one_le_factorization hN0).1 (Nat.dvd_of_mem_primeFactors hr)
    have h3 : ¬ 3 ≤ N.factorization r := fun h =>
      hcube r hrp ((hrp.pow_dvd_iff_le_factorization hN0).2 h)
    omega
  have hpw : ∀ r ∈ T, pw (e r) = r ^ N.factorization r := by
    intro r hr
    rcases hfac r hr with h | h <;> simp [e, pw, h, pow_two]
  have hsg : ∀ r ∈ T, sg (e r) = σ 1 (r ^ N.factorization r) := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    rw [sigma_one_apply_prime_pow hrp]
    rcases hfac r hr with h | h <;> simp [e, sg, h, Finset.sum_range_succ] <;> ring
  have hph : ∀ r ∈ T, ph (e r) = r ^ (N.factorization r - 1) * (r - 1) := by
    intro r hr
    rcases hfac r hr with h | h <;> simp [e, ph, h]
  refine ⟨(T.sort (· ≤ ·)).map e, ⟨by simp, ?_, ?_⟩, ?_⟩
  · have : ((T.sort (· ≤ ·)).map e).map Prod.fst = T.sort (· ≤ ·) := by
      rw [List.map_map]; exact List.map_id' _ ▸ rfl
    rw [this]
    exact ((Finset.pairwise_sort T (· ≤ ·)).and (Finset.sort_nodup T (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have hr' : r ∈ T := (Finset.mem_sort _).1 hr
    have hrp := Nat.prime_of_mem_primeFactors hr'
    refine ⟨hrp.two_le, hrp, fun hb => hsq r hrp ?_⟩
    have : 2 ≤ N.factorization r := by simpa [e] using hb
    exact (hrp.pow_dvd_iff_le_factorization hN0).2 this
  · have hA : (((T.sort (· ≤ ·)).map e).map pw).prod = N := by
      rw [List.map_map, sort_map_prod]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl hpw]
      conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hN0]
      rw [Nat.prod_factorization_eq_prod_primeFactors]
    have hS : (((T.sort (· ≤ ·)).map e).map sg).prod = σ 1 N := by
      rw [List.map_map, sort_map_prod]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl hsg,
        IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hN0,
        Nat.prod_factorization_eq_prod_primeFactors]
    have hP : (((T.sort (· ≤ ·)).map e).map ph).prod = φ N := by
      rw [List.map_map, sort_map_prod]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl hph,
        Nat.totient_eq_prod_factorization hN0, Nat.prod_factorization_eq_prod_primeFactors]
    unfold Good
    rw [hA, hS, hP, one_mul, one_mul, one_mul]
    exact hF

/-! ### `p = 7` -/

theorem valid7 : Valid c7 where
  sC_pos := by simp [c7]
  prod_gt := by
    intro A S P h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [c7] at h1 h2 h3 ⊢
    have h1' : (49 * S : ℤ) = 57 * A + 2697 := by exact_mod_cast h1
    have h2' : (7 * P : ℤ) = 6 * A - 282 := by
      have : (7 * P + 282 : ℤ) = 6 * A := by exact_mod_cast h2
      linarith
    have key : (343 * S * P : ℤ) = 342 * (A * A) + 108 * A - 760554 := by
      linear_combination (7 * P : ℤ) * h1' + (57 * A + 2697 : ℤ) * h2'
    have h3' : (7215 : ℤ) ≤ A := by exact_mod_cast h3
    have : (342 * (A * A) : ℤ) < 343 * S * P := by rw [key]; linarith
    exact_mod_cast this

theorem final7 {q : ℕ} (hq : q.Prime) (h7q : 7 ≠ q) (h3 : 3 * 7 ^ 2 ≤ q)
    (hJ : Jumps (7 ^ 2 * q)) :
    Final c7 (7 ^ 2 * q + 12) (σ 1 (7 ^ 2 * q + 12)) (φ (7 ^ 2 * q + 12)) := by
  obtain ⟨hφ, hσ⟩ := (jumps_iff_forms (by norm_num) hq h7q).1 hJ
  rw [hφ, hσ]
  simp only [Final, c7, sigmaForm, phiForm]
  norm_num at h3 ⊢
  refine ⟨by ring, by omega, by omega⟩

theorem mem_sq7 {r : ℕ} (hr : r.Prime) (h : r ∣ 282) : r ∈ c7.sq := by
  have e : (282 : ℕ) = 2 * (3 * 47) := by norm_num
  rw [e] at h
  simp only [c7, List.mem_cons, List.not_mem_nil, or_false]
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h))

/-- Any kernel certificate `dfs c7 fuel k 2 1 1 1 = true` proves `BoxEmpty 7 k`. -/
theorem boxEmpty_seven_of_dfs {fuel k : ℕ} (h : dfs c7 fuel k 2 1 1 1 = true) :
    BoxEmpty 7 k := by
  rintro ⟨q, -, hq, h7q, h3, hJ, hk⟩
  have hF := final7 hq h7q h3 hJ
  have hN0 : 7 ^ 2 * q + 12 ≠ 0 := by omega
  have hsq : ∀ r, r.Prime → r ^ 2 ∣ 7 ^ 2 * q + 12 → r ∈ c7.sq := fun r hr hd =>
    mem_sq7 hr (dvd_pC_of_sq_dvd hF.2.1 hr hd)
  have hcube : ∀ r, r.Prime → ¬ r ^ 3 ∣ 7 ^ 2 * q + 12 := by
    intro r hr hd
    have h2 := sq_dvd_pC_of_cube_dvd hF.2.1 hr hd
    have hm := mem_sq7 hr (dvd_trans (dvd_pow_self r two_ne_zero) h2)
    simp only [c7, List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [c7] at h2
    rcases hm with rfl | rfl | rfl <;> norm_num at h2
  obtain ⟨L, hL, hG⟩ := good_of_final hN0 hF hsq hcube
  rw [hk] at hL
  exact dfs_sound valid7 fuel k 2 1 1 1 h L hL hG

/-! ### `p = 71` -/

theorem valid71 : Valid c71 where
  sC_pos := by simp [c71]
  prod_gt := by
    intro A S P h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [c71] at h1 h2 h3 ⊢
    have h1' : (5041 * S : ℤ) = 5113 * A + 25773769 := by exact_mod_cast h1
    have h2' : (71 * P : ℤ) = 70 * A - 352858 := by
      have : (71 * P + 352858 : ℤ) = 70 * A := by exact_mod_cast h2
      linarith
    have key : (357911 * S * P : ℤ) = 357910 * (A * A) + 876 * A - 9094480581802 := by
      linear_combination (71 * P : ℤ) * h1' + (5113 * A + 25773769 : ℤ) * h2'
    have h3' : (76235055 : ℤ) ≤ A := by exact_mod_cast h3
    have hAA : (76235055 : ℤ) * 76235055 ≤ A * A := by nlinarith
    have : (35790999 * (A * A) : ℤ) < 35791100 * S * P := by
      have : (35791100 * S * P : ℤ) = 100 * (357911 * S * P) := by ring
      rw [this, key]; nlinarith
    exact_mod_cast this

theorem final71 {q : ℕ} (hq : q.Prime) (h71q : 71 ≠ q) (h3 : 3 * 71 ^ 2 ≤ q)
    (hJ : Jumps (71 ^ 2 * q)) :
    Final c71 (71 ^ 2 * q + 12) (σ 1 (71 ^ 2 * q + 12)) (φ (71 ^ 2 * q + 12)) := by
  obtain ⟨hφ, hσ⟩ := (jumps_iff_forms (by norm_num) hq h71q).1 hJ
  rw [hφ, hσ]
  simp only [Final, c71, sigmaForm, phiForm]
  norm_num at h3 ⊢
  refine ⟨by ring, by omega, by omega⟩

theorem mem_sq71 {r : ℕ} (hr : r.Prime) (h : r ∣ 352858) : r ∈ c71.sq := by
  have e : (352858 : ℕ) = 2 * (11 * (43 * 373)) := by norm_num
  rw [e] at h
  simp only [c71, List.mem_cons, List.not_mem_nil, or_false]
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h))
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h)))

/-- Any kernel certificate `dfs c71 fuel k 2 1 1 1 = true` proves `BoxEmpty 71 k`. -/
theorem boxEmpty_seventyone_of_dfs {fuel k : ℕ} (h : dfs c71 fuel k 2 1 1 1 = true) :
    BoxEmpty 71 k := by
  rintro ⟨q, -, hq, h71q, h3, hJ, hk⟩
  have hF := final71 hq h71q h3 hJ
  have hN0 : 71 ^ 2 * q + 12 ≠ 0 := by omega
  have hsq : ∀ r, r.Prime → r ^ 2 ∣ 71 ^ 2 * q + 12 → r ∈ c71.sq := fun r hr hd =>
    mem_sq71 hr (dvd_pC_of_sq_dvd hF.2.1 hr hd)
  have hcube : ∀ r, r.Prime → ¬ r ^ 3 ∣ 71 ^ 2 * q + 12 := by
    intro r hr hd
    have h2 := sq_dvd_pC_of_cube_dvd hF.2.1 hr hd
    have hm := mem_sq71 hr (dvd_trans (dvd_pow_self r two_ne_zero) h2)
    simp only [c71, List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [c71] at h2
    rcases hm with rfl | rfl | rfl | rfl <;> norm_num at h2
  obtain ⟨L, hL, hG⟩ := good_of_final hN0 hF hsq hcube
  rw [hk] at hL
  exact dfs_sound valid71 fuel k 2 1 1 1 h L hL hG

end PhiSigmaBox.Real
