/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 14 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_14_0 : checkRange 14 1 281 = true := by decide +kernel
theorem cert_14_1 : checkRange 14 282 281 = true := by decide +kernel
theorem cert_14_2 : checkRange 14 563 281 = true := by decide +kernel
theorem cert_14_3 : checkRange 14 844 281 = true := by decide +kernel
theorem cert_14_4 : checkRange 14 1125 281 = true := by decide +kernel
theorem cert_14_5 : checkRange 14 1406 281 = true := by decide +kernel
theorem cert_14_6 : checkRange 14 1687 281 = true := by decide +kernel
theorem cert_14_7 : checkRange 14 1968 281 = true := by decide +kernel
theorem cert_14_8 : checkRange 14 2249 281 = true := by decide +kernel
theorem cert_14_9 : checkRange 14 2530 281 = true := by decide +kernel
theorem cert_14_10 : checkRange 14 2811 281 = true := by decide +kernel
theorem cert_14_11 : checkRange 14 3092 281 = true := by decide +kernel
theorem cert_14_12 : checkRange 14 3373 281 = true := by decide +kernel
theorem cert_14_13 : checkRange 14 3654 281 = true := by decide +kernel
theorem cert_14_14 : checkRange 14 3935 281 = true := by decide +kernel
theorem cert_14_15 : checkRange 14 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
