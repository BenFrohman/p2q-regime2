/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 22 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_22_0 : checkRange 22 1 281 = true := by decide +kernel
theorem cert_22_1 : checkRange 22 282 281 = true := by decide +kernel
theorem cert_22_2 : checkRange 22 563 281 = true := by decide +kernel
theorem cert_22_3 : checkRange 22 844 281 = true := by decide +kernel
theorem cert_22_4 : checkRange 22 1125 281 = true := by decide +kernel
theorem cert_22_5 : checkRange 22 1406 281 = true := by decide +kernel
theorem cert_22_6 : checkRange 22 1687 281 = true := by decide +kernel
theorem cert_22_7 : checkRange 22 1968 281 = true := by decide +kernel
theorem cert_22_8 : checkRange 22 2249 281 = true := by decide +kernel
theorem cert_22_9 : checkRange 22 2530 281 = true := by decide +kernel
theorem cert_22_10 : checkRange 22 2811 281 = true := by decide +kernel
theorem cert_22_11 : checkRange 22 3092 281 = true := by decide +kernel
theorem cert_22_12 : checkRange 22 3373 281 = true := by decide +kernel
theorem cert_22_13 : checkRange 22 3654 281 = true := by decide +kernel
theorem cert_22_14 : checkRange 22 3935 281 = true := by decide +kernel
theorem cert_22_15 : checkRange 22 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
