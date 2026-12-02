/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import BenVerbatimFixed.Defs

/-! DIAGNOSTIC ONLY (not part of the proof): where does `decide +kernel` get stuck?
`checkSmallRangeN a b` is Ben's `checkSmallRange` with the two range bounds as parameters. -/

namespace Conjecture3.Regime2.BenVerbatimFixed

def checkSmallRangeN (a b : ℕ) : Bool :=
  (List.range a).all fun m0 =>
    let m : ℤ := ↑(m0 + 1)
    (List.range b).all fun d0 =>
      let d : ℤ := ↑(d0 + 1)
      let disc := Delta m d
      if disc < 0 then true
      else
        let s : ℤ := ↑(Nat.sqrt disc.toNat)
        if s * s ≠ disc then true
        else
          let num1 := 3 * d ^ 2 + 2 * d + s
          let num2 := 3 * d ^ 2 + 2 * d - s
          let ok1 := if num1 % (2 * m) == 0 then
            let r := num1 / (2 * m)
            let p := r - d
            !(0 < p && d ^ 2 < 15 * p && Nat.Prime r.toNat && Nat.Prime p.toNat)
          else true
          let ok2 := if num2 % (2 * m) == 0 then
            let r := num2 / (2 * m)
            let p := r - d
            !(0 < p && d ^ 2 < 15 * p && Nat.Prime r.toNat && Nat.Prime p.toNat)
          else true
          ok1 && ok2



theorem diag_sqrt : Nat.sqrt 1000000 = 1000 := by decide +kernel
theorem diag_prime : Nat.Prime 1000003 := by decide +kernel
theorem diag_prime_small : Nat.Prime 49 → False := by decide +kernel
theorem diag_range_1_10 : checkSmallRangeN 1 10 = true := by decide +kernel
theorem diag_range_1_200 : checkSmallRangeN 1 200 = true := by decide +kernel
theorem diag_range_1_4492 : checkSmallRangeN 1 4492 = true := by decide +kernel
theorem diag_range_2_10_plain : checkSmallRangeN 1 10 = true := by decide

end Conjecture3.Regime2.BenVerbatimFixed
