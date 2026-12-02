/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import PhiSigmaBox.RealBox
import PhiSigmaBox.RealBoxCert

/-!
# PhiSigmaBox.RealBoxMain: the real Regime 2 boxes `(7, 6)`, `(7, 7)`, `(7, 8)`, `(71, 6)`, `(71, 7)`

`BoxEmpty p k` does not require `N = p²q + 12` to be square-free. Each theorem below is
unconditional: no hypothesis beyond the definition, and `h_strip` is not used.
`BoxEmpty 7 9` is **not** proved here and stays open.
-/

namespace PhiSigmaBox.Real

/-- **The real box `(7, 6)` is empty.** -/
theorem box_empty_7_6 : BoxEmpty 7 6 := boxEmpty_seven_of_dfs cert_7_6

/-- **The real box `(7, 7)` is empty.** -/
theorem box_empty_7_7 : BoxEmpty 7 7 := boxEmpty_seven_of_dfs cert_7_7

/-- **The real box `(7, 8)` is empty.** -/
theorem box_empty_7_8 : BoxEmpty 7 8 := boxEmpty_seven_of_dfs cert_7_8

/-- **The real box `(71, 6)` is empty.** -/
theorem box_empty_71_6 : BoxEmpty 71 6 := boxEmpty_seventyone_of_dfs cert_71_6

/-- **The real box `(71, 7)` is empty.** -/
theorem box_empty_71_7 : BoxEmpty 71 7 := boxEmpty_seventyone_of_dfs cert_71_7

end PhiSigmaBox.Real
