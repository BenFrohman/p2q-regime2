/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 1 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_1_0 : checkRange 1 1 281 = true := by decide +kernel
theorem cert_1_1 : checkRange 1 282 281 = true := by decide +kernel
theorem cert_1_2 : checkRange 1 563 281 = true := by decide +kernel
theorem cert_1_3 : checkRange 1 844 281 = true := by decide +kernel
theorem cert_1_4 : checkRange 1 1125 281 = true := by decide +kernel
theorem cert_1_5 : checkRange 1 1406 281 = true := by decide +kernel
theorem cert_1_6 : checkRange 1 1687 281 = true := by decide +kernel
theorem cert_1_7 : checkRange 1 1968 281 = true := by decide +kernel
theorem cert_1_8 : checkRange 1 2249 281 = true := by decide +kernel
theorem cert_1_9 : checkRange 1 2530 281 = true := by decide +kernel
theorem cert_1_10 : checkRange 1 2811 281 = true := by decide +kernel
theorem cert_1_11 : checkRange 1 3092 281 = true := by decide +kernel
theorem cert_1_12 : checkRange 1 3373 281 = true := by decide +kernel
theorem cert_1_13 : checkRange 1 3654 281 = true := by decide +kernel
theorem cert_1_14 : checkRange 1 3935 281 = true := by decide +kernel
theorem cert_1_15 : checkRange 1 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
