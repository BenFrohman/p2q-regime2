/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# PhiSigmaBox.BoxDefs: the Boolean box checker (core Lean only)

This file imports nothing, so `decide +kernel` on a box certificate evaluates core `Nat`
arithmetic only. The soundness proofs live in `PhiSigmaBox/Box.lean`.

* `isPrimeB n`: trial-division primality test.
* `sigmaForm p q = (1 + p + p²)(1 + q)` and `phiForm p q = p(p - 1)(q - 1)`: the closed forms of
  `σ(p²q)` and `φ(p²q)` proved in `PhiSigmaBox/Certificate.lean`.
* `checkBox Q pLo pHi qLo qHi`: checks `Q p q (σ(p²q)) (φ(p²q))` (via the closed forms) for every
  pair of distinct primes with `pLo ≤ p ≤ pHi`, `qLo ≤ q ≤ qHi`.

The property `Q` is a parameter. Ben's jump equations and target reciprocal sum have not been
supplied, so no specific property from the ledger is encoded here.
-/

namespace PhiSigmaBox

/-- Trial-division primality test. -/
def isPrimeB (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || n % d != 0

/-- Closed form of `σ(p²q)` for distinct primes `p, q`. -/
def sigmaForm (p q : Nat) : Nat := (1 + p + p ^ 2) * (1 + q)

/-- Closed form of `φ(p²q)` for distinct primes `p, q`. -/
def phiForm (p q : Nat) : Nat := p * (p - 1) * (q - 1)

/-- The pair `(p, q)` is in the box and consists of two distinct primes. -/
def boxGuard (pLo qLo p q : Nat) : Bool :=
  decide (pLo ≤ p) && decide (qLo ≤ q) && isPrimeB p && isPrimeB q && p != q

/-- Reflection checker over the box `[pLo, pHi] × [qLo, qHi]`. -/
def checkBox (Q : Nat → Nat → Nat → Nat → Bool) (pLo pHi qLo qHi : Nat) : Bool :=
  (List.range (pHi + 1)).all fun p =>
    (List.range (qHi + 1)).all fun q =>
      !boxGuard pLo qLo p q || Q p q (sigmaForm p q) (phiForm p q)

/-- Demonstration property only (not one of Ben's jump equations):
`φ(N) · σ(N) < N²` for `N = p²q`. -/
def demoQ (p q s t : Nat) : Bool := decide (t * s < (p ^ 2 * q) ^ 2)

end PhiSigmaBox
