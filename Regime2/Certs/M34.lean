/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 34 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_34_0 : checkRange 34 1 281 = true := by decide +kernel
theorem cert_34_1 : checkRange 34 282 281 = true := by decide +kernel
theorem cert_34_2 : checkRange 34 563 281 = true := by decide +kernel
theorem cert_34_3 : checkRange 34 844 281 = true := by decide +kernel
theorem cert_34_4 : checkRange 34 1125 281 = true := by decide +kernel
theorem cert_34_5 : checkRange 34 1406 281 = true := by decide +kernel
theorem cert_34_6 : checkRange 34 1687 281 = true := by decide +kernel
theorem cert_34_7 : checkRange 34 1968 281 = true := by decide +kernel
theorem cert_34_8 : checkRange 34 2249 281 = true := by decide +kernel
theorem cert_34_9 : checkRange 34 2530 281 = true := by decide +kernel
theorem cert_34_10 : checkRange 34 2811 281 = true := by decide +kernel
theorem cert_34_11 : checkRange 34 3092 281 = true := by decide +kernel
theorem cert_34_12 : checkRange 34 3373 281 = true := by decide +kernel
theorem cert_34_13 : checkRange 34 3654 281 = true := by decide +kernel
theorem cert_34_14 : checkRange 34 3935 281 = true := by decide +kernel
theorem cert_34_15 : checkRange 34 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
