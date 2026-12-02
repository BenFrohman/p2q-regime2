/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import PhiSigmaBox.BoxDefs

/-!
# PhiSigmaBox.P7BoxDefs: the Boolean search for the boxes `(7, k)` (core Lean only)

This file imports only the core-only `PhiSigmaBox.BoxDefs` (for `isPrimeB`), so `decide +kernel`
on a certificate evaluates core `Nat` and `Bool` operations only. Soundness is proved in
`PhiSigmaBox/P7Box.lean`.

For `p = 7`, a square-free `N = 7²q + 12 = r₁ ⋯ r_k` satisfying both jump equations has
`49 σ(N) = 57 N + 2697` and `7 φ(N) + 282 = 6 N`, with `N ≥ 7215`. The search runs over prime
prefixes `r₁ < r₂ < ⋯` and carries `A = ∏ rᵢ`, `S = ∏ (rᵢ + 1)`, `P = ∏ (rᵢ - 1)`.

* `stopB m A S r`: `49 S (r + 1)^m ≤ 57 A r^m`. Then no `m` further factors `≥ r` reach
  `σ(N)/N > 57/49`; the loop over `r` stops.
* `pruneB A S P r`: `r` is not prime, or `343 S' P' ≤ 342 A'²` for the extended prefix
  (`A' = A r`, `S' = S (r + 1)`, `P' = P (r - 1)`). Since `343 σ(N) φ(N) = 342 N² + 108 N - 760554`
  and `N ≥ 7215`, every solution has `343 σ(N) φ(N) > 342 N²`, and each further factor
  `(x + 1)(x - 1) ≤ x²` only lowers the left side.
* `finalB A S P`: the exact equations `49 S = 57 A + 2697`, `7 P + 282 = 6 A` and `7215 ≤ A`.
-/

namespace PhiSigmaBox.P7

/-- The exact final test on `N = A`, `σ(N) = S`, `φ(N) = P`. -/
def finalB (A S P : Nat) : Bool :=
  (49 * S == 57 * A + 2697) && (7 * P + 282 == 6 * A) && decide (7215 ≤ A)

/-- Stop test for the next factor `r` when `m` factors remain. -/
def stopB (m A S r : Nat) : Bool :=
  decide (0 < r) && decide (49 * S * (r + 1) ^ m ≤ 57 * A * r ^ m)

/-- Prune test for extending the prefix `(A, S, P)` by `r`. -/
def pruneB (A S P r : Nat) : Bool :=
  !isPrimeB r || decide (343 * (S * (r + 1)) * (P * (r - 1)) ≤ 342 * ((A * r) * (A * r)))

/-- Fuelled loop over `r, r + 1, …` until `stop` holds. `false` if the fuel runs out. -/
def loopB (child stop : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => false
  | r, fuel + 1 => stop r || (child r && loopB child stop (r + 1) fuel)

/-- Depth-first search with `m` factors remaining, all `≥ lo`, over the prefix `(A, S, P)`. -/
def dfs (fuel : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, A, S, P => !finalB A S P
  | m + 1, lo, A, S, P =>
    loopB (fun r => pruneB A S P r || dfs fuel m (r + 1) (A * r) (S * (r + 1)) (P * (r - 1)))
      (stopB (m + 1) A S) lo fuel
termination_by structural m => m

end PhiSigmaBox.P7
