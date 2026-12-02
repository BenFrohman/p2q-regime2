/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import BenVerbatimFixed.Core
import BenVerbatimFixed.Check

namespace Conjecture3.Regime2.BenVerbatimFixed

/-- Ben's statement, verbatim. -/
theorem regime2_narrow_hensel_strip_empty (p r : ℤ)
    (hp : Nat.Prime p.toNat) (hr : Nat.Prime r.toNat)
    (h_lower : p < r) (h_strip : (r - p) ^ 2 < 15 * p)
    (h_div : r ^ 2 ∣ L p) : False :=
  regime2_narrow_hensel_strip_empty_of_check p r hp hr h_lower h_strip h_div checkSmallRange_true

end Conjecture3.Regime2.BenVerbatimFixed
