/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import BenVerbatimFixed.Core

/-! Ben's `checkSmallRange_true`, with `decide` replaced by `decide +kernel`
(plain `decide` fails with `maximum recursion depth has been reached`). -/

namespace Conjecture3.Regime2.BenVerbatimFixed

set_option maxRecDepth 1000000 in
lemma checkSmallRange_true : checkSmallRange = true := by decide +kernel

end Conjecture3.Regime2.BenVerbatimFixed
