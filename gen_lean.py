#!/usr/bin/env python3
"""Generates the Lean sources of p2q-regime2-private (deterministic; rerun to regenerate)."""
from math import isqrt
import os
D0 = 4493
HDR = '''/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
'''
os.makedirs('Regime2', exist_ok=True)
def w(path, s):
    open(path, 'w').write(s)

# ---------------- Basic.lean ----------------
s = [HDR, '''import Mathlib.Tactic

/-!
# Conjecture3.Regime2: definitions and the Runge squeeze for `d ≥ 4493`

`L`, `Q`, `Delta`, `Delta9` are Ben's definitions, verbatim, in Ben's namespace.
For each `1 ≤ m ≤ 45`, `Q m d` is rewritten to a closed quadratic (the integer division by 18 is
evaluated once by `decide`), and the three Runge facts are proved by linear arithmetic over
polynomial monomials, with the hint `(d - 4493)^2 ≥ 0`, `d - 4493 ≥ 0`.
-/

namespace Conjecture3.Regime2

def L (p : ℤ) : ℤ := p ^ 3 - p ^ 2 - 12

def Q (m d : ℤ) : ℤ :=
  9 * d ^ 2 + (6 - 2 * m) * d + ((36 - 36 * m) - (6 - 2 * m) ^ 2) / 18

def Delta (m d : ℤ) : ℤ :=
  (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12)

def Delta9 (m d : ℤ) : ℤ := 9 * Delta m d

''']
for m in range(1, 46):
    a = 6 - 2*m
    b = ((36 - 36*m) - (6 - 2*m)**2) // 18
    s.append(f'''theorem Q_{m} (d : ℤ) : Q {m} d = 9 * d ^ 2 + ({a}) * d + ({b}) := by
  have hc : ((36 - 36 * ({m} : ℤ)) - (6 - 2 * ({m} : ℤ)) ^ 2) / 18 = {b} := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
''')
    for nm, goal in (('lo', f'(Q {m} d - 1) ^ 2 < Delta9 {m} d'), ('up', f'Delta9 {m} d < (Q {m} d + 1) ^ 2')):
        s.append(f'''theorem trap_{nm}_{m} (d : ℤ) (hd : {D0} ≤ d) : {goal} := by
  have h0 : (0 : ℤ) ≤ d - {D0} := by linarith
  rw [Q_{m}]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
''')
    A, B, C = None, None, None
    num = -4*m*(m+3); bb = num//18; cc = num - 18*bb
    A, B, C = cc, -2*a*bb, -(bb*bb + 432*m)
    # sanity: Delta9 - Q^2 == A d^2 + B d + C
    for dd in (1, 7, 4493, 10**6):
        Qv = 9*dd*dd + a*dd + b
        D9 = 9*((3*dd*dd+2*dd)**2 - 4*m*(dd**3+dd*dd+12))
        assert D9 - Qv*Qv == A*dd*dd + B*dd + C, m
    head = f'''theorem ne_{m} (d : ℤ) (hd : {D0} ≤ d) : Delta9 {m} d ≠ Q {m} d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - {D0} := by linarith
  rw [Q_{m}]
  unfold Delta9 Delta
  intro h
'''
    if A == 0:
        assert B < 0 or (B == 0 and C != 0)
        s.append(head + f'''  -- Delta9 - Q^2 = {B}*d + ({C}) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
''')
    else:
        R = (-B + isqrt(max(0, B*B - 4*A*C))) // (2*A)
        while A*(R+1)**2 + B*(R+1) + C <= 0: R += 1
        while A*R*R + B*R + C > 0: R -= 1
        assert A*(R+1)**2 + B*(R+1) + C > 0
        if R >= D0:
            assert A*D0*D0 + B*D0 + C < 0 and A*R*R + B*R + C < 0
            s.append(head + f'''  -- Delta9 - Q^2 = {A}*d^2 + ({B})*d + ({C}); < 0 on [{D0},{R}], > 0 from {R+1}
  rcases le_or_gt d {R} with h1 | h1
  · have h2 : (0 : ℤ) ≤ {R} - d := by linarith
    first
    | linarith [mul_nonneg h0 h2]
    | nlinarith [mul_nonneg h0 h2]
  · have h2 : (0 : ℤ) ≤ d - {R+1} := by linarith
    first
    | linarith [mul_nonneg h2 h2, h2]
    | nlinarith [mul_nonneg h2 h2, h2]
''')
        else:
            assert 2*A*D0 + B >= 0 and A*D0*D0 + B*D0 + C > 0
            s.append(head + f'''  -- Delta9 - Q^2 = {A}*d^2 + ({B})*d + ({C}) > 0 for d ≥ {D0}
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
''')
lst = ',\n    '.join(f'⟨trap_lo_{m} d hd, trap_up_{m} d hd, ne_{m} d hd⟩' for m in range(1, 46))
s.append(f'''
/-- Ben's Step 1 statement (Runge squeeze), unchanged. -/
theorem delta9_not_sq_large (m d : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 45) (hd : {D0} ≤ d) :
    (Q m d - 1) ^ 2 < Delta9 m d ∧ Delta9 m d < (Q m d + 1) ^ 2 ∧ Delta9 m d ≠ (Q m d) ^ 2 := by
  interval_cases m
  exacts [{lst}]

/-- `Q m d ≥ 0` in the large range (needed to read off `3|s| = Q` from the squeeze). -/
theorem Q_nonneg (m d : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 44) (hd : {D0} ≤ d) : 0 ≤ Q m d := by
  unfold Q
  have ht : -18000 ≤ (36 - 36 * m) - (6 - 2 * m) ^ 2 := by nlinarith
  have hc : -1000 ≤ ((36 - 36 * m) - (6 - 2 * m) ^ 2) / 18 := by
    generalize (36 - 36 * m) - (6 - 2 * m) ^ 2 = X at ht ⊢
    omega
  have hd0 : (0 : ℤ) ≤ d := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hm2 hd0, mul_le_mul_of_nonneg_right hd hd0]

/-- Integer squeeze: a square strictly between `(q-1)^2` and `(q+1)^2`, other than `q^2`,
does not exist. -/
theorem squeeze (q t D : ℤ) (ht : 0 ≤ t) (hq : 0 ≤ q) (h1 : (q - 1) ^ 2 < D)
    (h2 : D < (q + 1) ^ 2) (hD : D = t ^ 2) (hne : D ≠ q ^ 2) : False := by
  subst hD
  have a : q - 1 < t := by
    by_contra h
    push_neg at h
    have : t * t ≤ (q - 1) * (q - 1) := mul_self_le_mul_self ht h
    nlinarith
  have b : t < q + 1 := by
    by_contra h
    push_neg at h
    have : (q + 1) * (q + 1) ≤ t * t := mul_self_le_mul_self (by linarith) h
    nlinarith
  have hq' : t = q := by omega
  exact hne (by rw [hq'])

end Conjecture3.Regime2
''')
w('Regime2/Basic.lean', ''.join(s))

w('Regime2/CheckerDefs.lean', HDR + '''/-!
# Finite checker (core Lean only, no imports)

This file imports nothing, so `decide +kernel` on the certificates evaluates core `Int`/`Nat`
operations only. Soundness is proved in `Regime2.Checker`.
-/

namespace Conjecture3.Regime2

/-- `Delta` written with multiplication only (proved equal to `Delta` in `Regime2.Checker`). -/
def deltaFast (m d : Int) : Int :=
  (3 * d * d + 2 * d) * (3 * d * d + 2 * d) - 4 * m * (d * d * d + d * d + 12)

/-- Fuelled Newton step for the integer square root (output re-checked, never trusted). -/
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
      let y := (x + n / x) / 2
      if y < x then isqrtAux fuel n y else x

/-- Root candidate test, given `rem = num % (2m)` and `r = num / (2m)`. `true` means: not an
exact root, or `r - d ≤ 0`, or outside the strip, or `r ∈ {6, 49}`. -/
def rootR (d rem r : Int) : Bool :=
  decide (rem ≠ 0) || decide (r - d ≤ 0) || decide (15 * (r - d) ≤ d * d) ||
    decide (r = 6) || decide (r = 49)

def rootOK (m d num : Int) : Bool := rootR d (num % (2 * m)) (num / (2 * m))

/-- Check with a proposed square root `S` of `deltaFast m d`. -/
def checkWith (m d S : Int) : Bool :=
  decide (0 ≤ S) && decide (S * S ≤ deltaFast m d) && decide (deltaFast m d < (S + 1) * (S + 1)) &&
    (decide (S * S ≠ deltaFast m d) ||
      (rootOK m d (3 * d * d + 2 * d + S) && rootOK m d (3 * d * d + 2 * d - S)))

def checkPair (m d : Int) : Bool :=
  decide (deltaFast m d < 0) ||
    checkWith m d (isqrtAux 64 (deltaFast m d).toNat (3 * d * d + 2 * d + 1).toNat : Int)

/-- `checkRange m lo n` checks `d = lo, …, lo + n - 1`. -/
def checkRange (m lo : Int) : Nat → Bool
  | 0 => true
  | n + 1 => checkPair m (lo + n) && checkRange m lo n

end Conjecture3.Regime2
''')

# ---------------- Checker.lean ----------------
w('Regime2/Checker.lean', HDR + '''import Regime2.Basic
import Regime2.CheckerDefs

/-!
# Kernel-checkable finite checker for `1 ≤ d ≤ 4492` and its soundness

No `Nat.sqrt`, `Nat.Prime` or `^` inside the checker (they reduce slowly in the kernel).
The square root is a fuelled Newton iteration whose output is never trusted: the checker itself
re-verifies the bracket `S*S ≤ D < (S+1)*(S+1)`, and soundness uses only the bracket.
The only strip candidates the checker lets through are `r = 6` and `r = 49` (both composite);
these are excluded in the main theorem from `Nat.Prime r.toNat`.
-/

namespace Conjecture3.Regime2

theorem deltaFast_eq (m d : ℤ) : deltaFast m d = Delta m d := by
  unfold deltaFast Delta
  ring

theorem rootOK_sound (m d num r : ℤ) (hm : 1 ≤ m) (h : num = 2 * m * r)
    (hc : rootOK m d num = true) (h1 : 0 < r - d) (h2 : d ^ 2 < 15 * (r - d)) :
    r = 6 ∨ r = 49 := by
  have hmod : num % (2 * m) = 0 := by
    rw [h]
    exact Int.mul_emod_right (2 * m) r
  have hdiv : num / (2 * m) = r := by
    rw [h]
    exact Int.mul_ediv_cancel_left r (by omega)
  unfold rootOK at hc
  rw [hmod, hdiv] at hc
  have e0 : ¬ ((0 : ℤ) ≠ 0) := fun h0 => h0 rfl
  have e1 : ¬ (r - d ≤ 0) := by omega
  have e2 : ¬ (15 * (r - d) ≤ d * d) := by nlinarith
  simp only [rootR, Bool.or_eq_true, decide_eq_true_eq] at hc
  by_contra hne
  push_neg at hne
  obtain ⟨e3, e4⟩ := hne
  tauto

theorem checkWith_sound (m d S s : ℤ) (hc : checkWith m d S = true) (hs : s ^ 2 = Delta m d) :
    rootOK m d (3 * d * d + 2 * d + s) = true := by
  unfold checkWith at hc
  rw [deltaFast_eq] at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
  rw [← hs] at h1 h2 h3
  have e : |s| * |s| = s ^ 2 := by rw [← sq, sq_abs]
  have ha : S ≤ |s| := by
    by_contra h
    push_neg at h
    have : |s| * |s| < S * S := mul_self_lt_mul_self (abs_nonneg s) h
    linarith
  have hb : |s| < S + 1 := by
    by_contra h
    push_neg at h
    have : (S + 1) * (S + 1) ≤ |s| * |s| := mul_self_le_mul_self (by linarith) h
    linarith
  have hS : |s| = S := le_antisymm (Int.lt_add_one_iff.mp hb) ha
  have hsq : S * S = s ^ 2 := by rw [← hS, e]
  rcases h3 with hf | ⟨hr1, hr2⟩
  · exact absurd hsq hf
  · rcases abs_choice s with h | h
    · rw [h] at hS
      rw [hS]
      exact hr1
    · have hs' : s = -S := by linarith
      rw [hs', show 3 * d * d + 2 * d + -S = 3 * d * d + 2 * d - S by ring]
      exact hr2

theorem checkPair_sound (m d s r : ℤ) (hm : 1 ≤ m) (hs : s ^ 2 = Delta m d)
    (hnum : 3 * d ^ 2 + 2 * d + s = 2 * m * r) (hc : checkPair m d = true)
    (h1 : 0 < r - d) (h2 : d ^ 2 < 15 * (r - d)) : r = 6 ∨ r = 49 := by
  unfold checkPair at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hneg | hw
  · rw [deltaFast_eq, ← hs] at hneg
    nlinarith [sq_nonneg s]
  · have hroot := checkWith_sound m d _ s hw hs
    exact rootOK_sound m d _ r hm (by rw [← hnum]; ring) hroot h1 h2

theorem checkRange_sound (m lo : ℤ) :
    ∀ (n k : ℕ), checkRange m lo n = true → k < n → checkPair m (lo + k) = true
  | 0, k, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, h, hk => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hk' : k < n
    · exact checkRange_sound m lo n k h.2 hk'
    · have hkn : k = n := by omega
      subst hkn
      exact h.1

theorem of_cert {m lo : ℤ} {n : ℕ} (h : checkRange m lo n = true) (d : ℤ) (h1 : lo ≤ d)
    (h2 : d < lo + n) : checkPair m d = true := by
  have := checkRange_sound m lo n (d - lo).toNat h (by omega)
  rwa [show lo + ((d - lo).toNat : ℤ) = d by omega] at this

end Conjecture3.Regime2
''')

# ---------------- Certs ----------------
CH = 281
chunks = []
lo = 1
while lo <= 4492:
    ln = min(CH, 4493 - lo)
    chunks.append((lo, ln)); lo += ln
assert sum(l for _, l in chunks) == 4492
groups = [range(1, 12), range(12, 23), range(23, 34), range(34, 45)]
for gi, g in enumerate(groups):
    c = [HDR, f'''import Regime2.CheckerDefs

/-! # Finite certificates, m = {g.start}..{g.stop-1} (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

''']
    for m in g:
        for k, (lo, ln) in enumerate(chunks):
            c.append(f'theorem cert_{m}_{k} : checkRange {m} {lo} {ln} = true := by decide +kernel\n')
        c.append('\n')
    c.append('end Conjecture3.Regime2\n')
    w(f'Regime2/Certs{gi+1}.lean', ''.join(c))

pairs = []
for m in range(1, 45):
    pairs.append(f'theorem pairs_{m} (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair {m} d = true := by\n')
    for k, (lo, ln) in enumerate(chunks):
        if k < len(chunks) - 1:
            pairs.append(f'  rcases lt_or_ge d {lo+ln} with h | h\n  · exact of_cert cert_{m}_{k} d (by omega) (by omega)\n')
        else:
            pairs.append(f'  exact of_cert cert_{m}_{k} d (by omega) (by omega)\n')
    pairs.append('\n')
pairs_txt = ''.join(pairs)
plist = ', '.join(f'pairs_{m} d h1 h2' for m in range(1, 45))
w('Regime2/Main.lean', HDR + f'''import Regime2.Checker
import Regime2.Certs1
import Regime2.Certs2
import Regime2.Certs3
import Regime2.Certs4

/-!
# Regime 2: the narrow Hensel strip is empty

Proof outline (Ben's): with `d := r - p`, `r^2 ∣ L p` gives `m r^2 = (3d^2+2d) r - (d^3+d^2+12)`;
`1 ≤ m ≤ 44`; `s := 2 m r - (3d^2+2d)` satisfies `h_num1 : 3*d^2+2*d+s = 2*m*r` and
`s^2 = Delta m d`. For `d ≥ 4493` the Runge squeeze `delta9_not_sq_large` is contradictory;
for `d ≤ 4492` the kernel-checked certificates leave only `r ∈ {{6, 49}}`, both composite.
-/

namespace Conjecture3.Regime2

{pairs_txt}theorem allPairs (m d : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 44) (h1 : 1 ≤ d) (h2 : d ≤ 4492) :
    checkPair m d = true := by
  interval_cases m
  exacts [{plist}]

/-- Step 3: Complete Unconditional Closure of Regime 2. (Statement verbatim from Ben.) -/
theorem regime2_narrow_hensel_strip_empty (p r : ℤ)
    (hp : Nat.Prime p.toNat) (hr : Nat.Prime r.toNat)
    (h_lower : p < r) (h_strip : (r - p) ^ 2 < 15 * p)
    (h_div : r ^ 2 ∣ L p) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, p = r - d := ⟨r - p, by ring⟩
  have hsd : r - (r - d) = d := by ring
  rw [hsd] at h_strip
  have hp2 : 2 ≤ r - d := by
    have := hp.two_le
    omega
  have hd1 : 1 ≤ d := by omega
  have hr_pos : 0 < r := by omega
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hd3 : 1 ≤ d ^ 3 := by nlinarith
  obtain ⟨k, hk⟩ := h_div
  have hL : L (r - d) = r ^ 3 - (3 * d + 1) * r ^ 2 + (3 * d ^ 2 + 2 * d) * r
      - (d ^ 3 + d ^ 2 + 12) := by
    unfold L
    ring
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = k - r + 3 * d + 1 := ⟨_, rfl⟩
  have hmr : m * r ^ 2 = (3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12) := by
    rw [hm_def]
    linear_combination hL - hk
  -- m bounds
  have hA0 : 0 ≤ 3 * d ^ 2 + 2 * d := by nlinarith
  have hm1 : 1 ≤ m := by
    have hrd : d + 2 ≤ r := by omega
    have h2 : (3 * d ^ 2 + 2 * d) * (d + 2) ≤ (3 * d ^ 2 + 2 * d) * r :=
      mul_le_mul_of_nonneg_left hrd hA0
    by_contra h
    push_neg at h
    have h1 : m * r ^ 2 ≤ 0 * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by omega) (sq_nonneg r)
    nlinarith
  have hm44 : m ≤ 44 := by
    by_contra h
    push_neg at h
    have h1 : 45 * r ^ 2 ≤ m * r ^ 2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg r)
    have hA : 3 * d ^ 2 + 2 * d < 45 * r := by nlinarith
    have h2 : (3 * d ^ 2 + 2 * d) * r < 45 * r * r := mul_lt_mul_of_pos_right hA hr_pos
    nlinarith
  -- s and Ben's identity h_num1
  obtain ⟨s, hs_def⟩ : ∃ s : ℤ, s = 2 * m * r - (3 * d ^ 2 + 2 * d) := ⟨_, rfl⟩
  have h_num1 : 3 * d ^ 2 + 2 * d + s = 2 * m * r := by
    rw [hs_def]
    ring
  have hs_sq : s ^ 2 = Delta m d := by
    unfold Delta
    rw [hs_def]
    linear_combination (4 * m) * hmr
  rcases le_or_gt 4493 d with hbig | hsmall
  · -- Runge squeeze
    obtain ⟨h1, h2, h3⟩ := delta9_not_sq_large m d hm1 (by omega) hbig
    have hD : Delta9 m d = (3 * |s|) ^ 2 := by
      unfold Delta9
      rw [mul_pow, sq_abs, ← hs_sq]
      ring
    exact squeeze (Q m d) (3 * |s|) (Delta9 m d) (by positivity) (Q_nonneg m d hm1 hm44 hbig)
      h1 h2 hD h3
  · -- finite range: kernel certificates
    have hc := allPairs m d hm1 hm44 hd1 (by omega)
    rcases checkPair_sound m d s r hm1 hs_sq h_num1 hc (by omega) h_strip with h6 | h49
    · subst h6
      first
      | exact absurd hr (by norm_num)
      | exact absurd hr (by decide)
      | (rw [show Int.toNat 6 = 6 from rfl] at hr; norm_num at hr)
    · subst h49
      first
      | exact absurd hr (by norm_num)
      | exact absurd hr (by decide)
      | (rw [show Int.toNat 49 = 49 from rfl] at hr; norm_num at hr)

end Conjecture3.Regime2
''')
w('Regime2.lean', HDR + 'import Regime2.Basic\nimport Regime2.CheckerDefs\nimport Regime2.Checker\nimport Regime2.Certs1\nimport Regime2.Certs2\nimport Regime2.Certs3\nimport Regime2.Certs4\nimport Regime2.Main\n')
w('Axioms.lean', HDR + 'import Regime2\n\n#print axioms Conjecture3.Regime2.regime2_narrow_hensel_strip_empty\n')
print('ok', chunks)
