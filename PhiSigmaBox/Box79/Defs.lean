/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import PhiSigmaBox.RealBoxDefs

/-!
# PhiSigmaBox.Box79.Defs: sharding the `dfs` search (core Lean only)

The top level of `dfs` is the loop `loopB child stop lo fuel`. `loopB_of_seg` says: if
`stop r || child r` holds on `[a, a + n)` and `stop` holds at `a + n`, the loop returns `true`
(given enough fuel). `segB` is that range check; `seg_join'` concatenates ranges. A shard is one
`segB f a n = true` statement proved by `decide +kernel`. Nothing here assumes anything about the
search: it only restates what `dfs` computes.
-/

namespace PhiSigmaBox.Real

/-- The body of the loop in `dfs`, one candidate prime `r` (exactly the lambda in `dfs`). -/
def childB (c : Cst) (fuel m A S P r : Nat) : Bool :=
  !primeOK c r ||
    (dfs c fuel m (r + 1) (A * r) (S * (r + 1)) (P * (r - 1)) &&
      (!(c.sq.any fun s => s == r) ||
        dfs c fuel m (r + 1) (A * (r * r)) (S * (1 + r + r * r)) (P * (r * (r - 1)))))

/-- `f a && f (a+1) && ... && f (a+n-1)`. -/
def segB (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | a, n + 1 => f a && segB f (a + 1) n

/-- One loop step: stop, or the child search succeeds. -/
def lvlG (m A S P r : Nat) : Bool := stopB c7 (m + 1) A S r || childB c7 2000 m A S P r

/-- Top level of `(7, 9)`: `dfs c7 2000 9 2 1 1 1`. -/
def lvl1 (r : Nat) : Bool := lvlG 8 1 1 1 r

/-- Second level under the first prime `r1`: `dfs c7 2000 8 (r1+1) (1*r1) (1*(r1+1)) (1*(r1-1))`. -/
def lvl2 (r1 r : Nat) : Bool := lvlG 7 (1 * r1) (1 * (r1 + 1)) (1 * (r1 - 1)) r

theorem dfs_succ (c : Cst) (fuel m lo A S P : Nat) :
    dfs c fuel (m + 1) lo A S P =
      (pfxB c A S P || (m == 0 && leaf1B c lo A S P && leaf2B c lo A S P) ||
        loopB (childB c fuel m A S P) (stopB c (m + 1) A S) lo fuel) := by
  first
    | rfl
    | (simp only [dfs]; rfl)
    | (unfold dfs childB; rfl)

theorem dfs_of_loop (c : Cst) (fuel m lo A S P : Nat)
    (h : loopB (childB c fuel m A S P) (stopB c (m + 1) A S) lo fuel = true) :
    dfs c fuel (m + 1) lo A S P = true := by
  rw [dfs_succ, h]
  simp

theorem loopB_of_seg (child stop : Nat → Bool) : ∀ (n a fuel : Nat), n < fuel →
    segB (fun r => stop r || child r) a n = true → stop (a + n) = true →
    loopB child stop a fuel = true := by
  intro n
  induction n with
  | zero =>
    intro a fuel hf _ hs
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Nat.add_zero] at hs
      simp [loopB, hs]
  | succ n ih =>
    intro a fuel hf hseg hs
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [segB, Bool.and_eq_true, Bool.or_eq_true] at hseg
      obtain ⟨h1, h2⟩ := hseg
      have hs' : stop (a + 1 + n) = true := by
        rw [show a + 1 + n = a + (n + 1) by omega]; exact hs
      rcases h1 with h1 | h1
      · simp [loopB, h1]
      · have := ih (a + 1) f (by omega) h2 hs'
        simp [loopB, h1, this]

theorem dfs_of_seg (c : Cst) (fuel m lo A S P n : Nat) (hf : n < fuel)
    (hseg : segB (fun r => stopB c (m + 1) A S r || childB c fuel m A S P r) lo n = true)
    (hstop : stopB c (m + 1) A S (lo + n) = true) :
    dfs c fuel (m + 1) lo A S P = true :=
  dfs_of_loop c fuel m lo A S P (loopB_of_seg _ _ n lo fuel hf hseg hstop)

theorem seg_join (f : Nat → Bool) : ∀ (n1 a n2 : Nat), segB f a n1 = true →
    segB f (a + n1) n2 = true → segB f a (n1 + n2) = true := by
  intro n1
  induction n1 with
  | zero =>
    intro a n2 _ h2
    simpa using h2
  | succ n ih =>
    intro a n2 h1 h2
    simp only [segB, Bool.and_eq_true] at h1
    have e : n + 1 + n2 = (n + n2) + 1 := by omega
    rw [e]
    simp only [segB, Bool.and_eq_true]
    refine ⟨h1.1, ih (a + 1) n2 h1.2 ?_⟩
    rw [show a + 1 + n = a + (n + 1) by omega]
    exact h2

theorem seg_join' (f : Nat → Bool) (n1 a n2 a2 : Nat) (e : a + n1 = a2)
    (h1 : segB f a n1 = true) (h2 : segB f a2 n2 = true) : segB f a (n1 + n2) = true := by
  subst e
  exact seg_join f n1 a n2 h1 h2

theorem childB_of_dfs (c : Cst) (fuel m A S P r : Nat)
    (h : dfs c fuel m (r + 1) (A * r) (S * (r + 1)) (P * (r - 1)) = true)
    (hs : (c.sq.any fun s => s == r) = false) : childB c fuel m A S P r = true := by
  simp [childB, h, hs]

end PhiSigmaBox.Real
