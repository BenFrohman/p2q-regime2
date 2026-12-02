/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 15 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_15_0 : checkRange 15 1 281 = true := by decide +kernel
theorem cert_15_1 : checkRange 15 282 281 = true := by decide +kernel
theorem cert_15_2 : checkRange 15 563 281 = true := by decide +kernel
theorem cert_15_3 : checkRange 15 844 281 = true := by decide +kernel
theorem cert_15_4 : checkRange 15 1125 281 = true := by decide +kernel
theorem cert_15_5 : checkRange 15 1406 281 = true := by decide +kernel
theorem cert_15_6 : checkRange 15 1687 281 = true := by decide +kernel
theorem cert_15_7 : checkRange 15 1968 281 = true := by decide +kernel
theorem cert_15_8 : checkRange 15 2249 281 = true := by decide +kernel
theorem cert_15_9 : checkRange 15 2530 281 = true := by decide +kernel
theorem cert_15_10 : checkRange 15 2811 281 = true := by decide +kernel
theorem cert_15_11 : checkRange 15 3092 281 = true := by decide +kernel
theorem cert_15_12 : checkRange 15 3373 281 = true := by decide +kernel
theorem cert_15_13 : checkRange 15 3654 281 = true := by decide +kernel
theorem cert_15_14 : checkRange 15 3935 281 = true := by decide +kernel
theorem cert_15_15 : checkRange 15 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
