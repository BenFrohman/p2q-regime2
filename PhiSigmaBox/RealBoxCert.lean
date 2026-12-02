/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import PhiSigmaBox.RealBoxDefs

/-!
# PhiSigmaBox.RealBoxCert: kernel certificates for the real Regime 2 boxes

Each certificate is `dfs c fuel k 2 1 1 1 = true`, checked by `decide +kernel` (kernel
evaluation of core `Nat`/`Bool`/`List` operations only). No certificate is written by hand;
the kernel evaluates the search. `(7, 9)` is not certified here.
-/

namespace PhiSigmaBox.Real

theorem cert_7_6 : dfs c7 2000 6 2 1 1 1 = true := by decide +kernel

theorem cert_7_7 : dfs c7 2000 7 2 1 1 1 = true := by decide +kernel

theorem cert_7_8 : dfs c7 2000 8 2 1 1 1 = true := by decide +kernel

theorem cert_71_6 : dfs c71 2000 6 2 1 1 1 = true := by decide +kernel

theorem cert_71_7 : dfs c71 2000 7 2 1 1 1 = true := by decide +kernel

end PhiSigmaBox.Real
