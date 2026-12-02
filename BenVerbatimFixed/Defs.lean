/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib

/-! Ben's t825u definitions and `checkSmallRange`, verbatim (only reordered: `delta9_not_sq_large`
now lives in `Core`). -/

namespace Conjecture3.Regime2.BenVerbatimFixed

def L (p : ℤ) : ℤ := p ^ 3 - p ^ 2 - 12

def Q (m d : ℤ) : ℤ :=
  9 * d ^ 2 + (6 - 2 * m) * d + ((36 - 36 * m) - (6 - 2 * m) ^ 2) / 18

def Delta (m d : ℤ) : ℤ :=
  (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12)

def Delta9 (m d : ℤ) : ℤ := 9 * Delta m d

def checkSmallRange : Bool :=
  (List.range 45).all fun m0 =>
    let m : ℤ := ↑(m0 + 1)
    (List.range 4492).all fun d0 =>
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


end Conjecture3.Regime2.BenVerbatimFixed
