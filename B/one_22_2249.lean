/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
/-!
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


theorem c : checkRange 22 2249 281 = true := by decide +kernel
end Conjecture3.Regime2
