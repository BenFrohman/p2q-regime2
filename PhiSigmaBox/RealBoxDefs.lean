/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# PhiSigmaBox.RealBoxDefs: the Boolean search for the real Regime 2 boxes (core Lean only)

This file imports nothing, so `decide +kernel` on a certificate evaluates core `Nat`, `Bool` and
`List` operations only. Soundness is proved in `PhiSigmaBox/RealBox.lean`.

For a prime `p` and `N = p²q + 12` satisfying both jump equations, the closed forms
`σ(p²q) = (1 + p + p²)(1 + q)` and `φ(p²q) = p(p - 1)(q - 1)` give, with
`L(p) = p³ - p² - 12` and `C(p) = (1 + p + p²)(p² - 12) + 12p²`,

  `p² σ(N) = (1 + p + p²) N + C(p)`,  `p φ(N) + L(p) = (p - 1) N`,  `N ≥ 3p⁴ + 12`.

`N` need **not** be square-free. If `r² ∣ N` for a prime `r`, then `r ∣ φ(N)`, so `r ∣ L(p)`;
and `r³ ∤ N` because `L(p)` is square-free for `p = 7, 71`. So every prime factor of `N` has
exponent `1`, or exponent `2` and divides `L(p)`. The search runs over strictly increasing
prime prefixes, each prime carrying exponent `1` or (if it divides `L(p)`) exponent `2`, and
carries `A = ∏ rᵉ`, `S = ∏ σ(rᵉ)`, `P = ∏ φ(rᵉ)`.

* `pfxB`: `u S P ≤ w A²`. Every solution has `u σ(N) φ(N) > w N²`, and each further prime
  power only lowers `σ φ / N²`.
* `stopB`: no `m` further prime powers with primes `≥ r` can complete the prefix: the
  abundancy ceiling `(1 + 1/r)^m` (when every prime allowed exponent `2` is `< r`) or
  `(r/(r-1))^m`, or the abundancy overshoot `(sA S - sB A) r^m ≥ sC`.
* `leafB`: with one factor left, its prime is determined: exponent `1` by a linear equation,
  exponent `2` from the finite list `sq`.
* `finalB`: the exact equations.
-/

namespace PhiSigmaBox.Real

/-- The constants of one box search. -/
structure Cst where
  /-- `p²` -/
  sA : Nat
  /-- `1 + p + p²` -/
  sB : Nat
  /-- `C(p) = (1 + p + p²)(p² - 12) + 12p²` -/
  sC : Nat
  /-- `p` -/
  pA : Nat
  /-- `p - 1` -/
  pB : Nat
  /-- `L(p) = p³ - p² - 12` -/
  pC : Nat
  /-- `3p⁴ + 12` -/
  A0 : Nat
  /-- prune constants: every solution has `w N² < u σ(N) φ(N)` -/
  u : Nat
  w : Nat
  /-- the primes dividing `L(p)` (the only primes allowed exponent `2`) -/
  sq : List Nat
  /-- trial divisors for the prime filter -/
  small : List Nat

/-- A filter that is `true` on every prime (it may also pass some composites). -/
def primeOK (c : Cst) (n : Nat) : Bool :=
  decide (2 ≤ n) && c.small.all fun d => decide (d < 2) || n == d || n % d != 0

/-- The exact final test on `N = A`, `σ(N) = S`, `φ(N) = P`. -/
def finalB (c : Cst) (A S P : Nat) : Bool :=
  (c.sA * S == c.sB * A + c.sC) && (c.pA * P + c.pC == c.pB * A) && decide (c.A0 ≤ A)

/-- Prefix prune: `u S P ≤ w A²`. -/
def pfxB (c : Cst) (A S P : Nat) : Bool :=
  decide (c.u * S * P ≤ c.w * (A * A))

/-- Stop test for the next prime `r` when `m` prime powers remain. -/
def stopB (c : Cst) (m A S r : Nat) : Bool :=
  (decide (0 < r) && (c.sq.all fun s => decide (s < r)) &&
      decide (c.sA * S * (r + 1) ^ m ≤ c.sB * A * r ^ m)) ||
    (decide (2 ≤ r) && decide (c.sA * S * r ^ m ≤ c.sB * A * (r - 1) ^ m)) ||
    (decide (c.sB * A < c.sA * S) && decide (c.sC ≤ (c.sA * S - c.sB * A) * r ^ m))

/-- One prime left, exponent `1`: the prime `x` solves `sA S (x + 1) = sB A x + sC`.
`true` means no `x ≥ lo` completes the prefix. `false` when undecided (`sA S = sB A`). -/
def leaf1B (c : Cst) (lo A S P : Nat) : Bool :=
  if c.sB * A < c.sA * S then
    decide (c.sC < c.sA * S) ||
      (decide ((c.sC - c.sA * S) / (c.sA * S - c.sB * A) < lo) ||
        !finalB c (A * ((c.sC - c.sA * S) / (c.sA * S - c.sB * A)))
          (S * ((c.sC - c.sA * S) / (c.sA * S - c.sB * A) + 1))
          (P * ((c.sC - c.sA * S) / (c.sA * S - c.sB * A) - 1)))
  else if c.sA * S < c.sB * A then
    decide (c.sA * S < c.sC) ||
      (decide ((c.sA * S - c.sC) / (c.sB * A - c.sA * S) < lo) ||
        !finalB c (A * ((c.sA * S - c.sC) / (c.sB * A - c.sA * S)))
          (S * ((c.sA * S - c.sC) / (c.sB * A - c.sA * S) + 1))
          (P * ((c.sA * S - c.sC) / (c.sB * A - c.sA * S) - 1)))
  else false

/-- One prime left, exponent `2`: the prime is in `sq`. -/
def leaf2B (c : Cst) (lo A S P : Nat) : Bool :=
  c.sq.all fun r => decide (r < lo) ||
    !finalB c (A * (r * r)) (S * (1 + r + r * r)) (P * (r * (r - 1)))

/-- Fuelled loop over `r, r + 1, …` until `stop` holds. `false` if the fuel runs out. -/
def loopB (child stop : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => false
  | r, fuel + 1 => stop r || (child r && loopB child stop (r + 1) fuel)

/-- Depth-first search with `m` prime powers remaining, all primes `≥ lo`, over the prefix
`(A, S, P)`. `true` means no completion satisfies `finalB`. -/
def dfs (c : Cst) (fuel : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, A, S, P => pfxB c A S P || !finalB c A S P
  | m + 1, lo, A, S, P =>
    pfxB c A S P || (m == 0 && leaf1B c lo A S P && leaf2B c lo A S P) ||
      loopB (fun r => !primeOK c r ||
          (dfs c fuel m (r + 1) (A * r) (S * (r + 1)) (P * (r - 1)) &&
            (!(c.sq.any fun s => s == r) ||
              dfs c fuel m (r + 1) (A * (r * r)) (S * (1 + r + r * r)) (P * (r * (r - 1))))))
        (stopB c (m + 1) A S) lo fuel
termination_by structural m => m

/-- The constants for `p = 7`: `L(7) = 282 = 2 · 3 · 47`, `C(7) = 2697`, `3 · 7⁴ + 12 = 7215`,
and `343 σ(N) φ(N) > 342 N²`. -/
def c7 : Cst where
  sA := 49
  sB := 57
  sC := 2697
  pA := 7
  pB := 6
  pC := 282
  A0 := 7215
  u := 343
  w := 342
  sq := [2, 3, 47]
  small := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

/-- The constants for `p = 71`: `L(71) = 352858 = 2 · 11 · 43 · 373`, `C(71) = 25773769`,
`3 · 71⁴ + 12 = 76235055`, and `35791100 σ(N) φ(N) > 35790999 N²`. -/
def c71 : Cst where
  sA := 5041
  sB := 5113
  sC := 25773769
  pA := 71
  pB := 70
  pC := 352858
  A0 := 76235055
  u := 35791100
  w := 35790999
  sq := [2, 11, 43, 373]
  small := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

end PhiSigmaBox.Real
