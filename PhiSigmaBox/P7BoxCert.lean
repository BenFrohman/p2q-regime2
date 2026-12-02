/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import PhiSigmaBox.P7BoxDefs

/-!
# PhiSigmaBox.P7BoxCert: kernel certificates for the boxes `(7, 6)`, `(7, 7)`, `(7, 8)`

Each certificate is `dfs 100 k 2 1 1 1 = true`, checked by `decide +kernel` (kernel evaluation of
core `Nat`/`Bool` operations only).
-/

namespace PhiSigmaBox.P7

theorem dfs_cert_6 : dfs 100 6 2 1 1 1 = true := by decide +kernel

theorem dfs_cert_7 : dfs 100 7 2 1 1 1 = true := by decide +kernel

theorem dfs_cert_8 : dfs 100 8 2 1 1 1 = true := by decide +kernel

end PhiSigmaBox.P7
