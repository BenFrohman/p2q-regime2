/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import PhiSigmaBox.BoxDefs

/-!
# PhiSigmaBox.DemoCert: an instance certificate checked by the kernel

`decide +kernel` evaluates `checkBox demoQ 2 60 2 60` in the kernel. `demoQ` is a demonstration
property (`φ(N) σ(N) < N²`), used only to exercise the checker; it is not a ledger equation.
-/

namespace PhiSigmaBox

theorem demo_cert : checkBox demoQ 2 60 2 60 = true := by decide +kernel

end PhiSigmaBox
