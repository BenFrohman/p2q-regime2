/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import PhiSigmaBox.RealBox

/-!
# PhiSigmaBox.RealBox79: probe for the real box `(7, 9)` (CI only)

This file is an experiment on a probe branch. `cert_7_9` is the same `decide +kernel` search
as the other boxes, with `k = 9`. If the kernel check fails or the fuel runs out, CI is red
and `BoxEmpty 7 9` stays open. Nothing here is written by hand.
-/

namespace PhiSigmaBox.Real

theorem cert_7_9 : dfs c7 2000 9 2 1 1 1 = true := by decide +kernel

/-- **The real box `(7, 9)` is empty** (only if CI turns green). -/
theorem box_empty_7_9 : BoxEmpty 7 9 := boxEmpty_seven_of_dfs cert_7_9

end PhiSigmaBox.Real
