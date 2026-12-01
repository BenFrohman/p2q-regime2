/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 33 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_33_0 : checkRange 33 1 281 = true := by decide +kernel
theorem cert_33_1 : checkRange 33 282 281 = true := by decide +kernel
theorem cert_33_2 : checkRange 33 563 281 = true := by decide +kernel
theorem cert_33_3 : checkRange 33 844 281 = true := by decide +kernel
theorem cert_33_4 : checkRange 33 1125 281 = true := by decide +kernel
theorem cert_33_5 : checkRange 33 1406 281 = true := by decide +kernel
theorem cert_33_6 : checkRange 33 1687 281 = true := by decide +kernel
theorem cert_33_7 : checkRange 33 1968 281 = true := by decide +kernel
theorem cert_33_8 : checkRange 33 2249 281 = true := by decide +kernel
theorem cert_33_9 : checkRange 33 2530 281 = true := by decide +kernel
theorem cert_33_10 : checkRange 33 2811 281 = true := by decide +kernel
theorem cert_33_11 : checkRange 33 3092 281 = true := by decide +kernel
theorem cert_33_12 : checkRange 33 3373 281 = true := by decide +kernel
theorem cert_33_13 : checkRange 33 3654 281 = true := by decide +kernel
theorem cert_33_14 : checkRange 33 3935 281 = true := by decide +kernel
theorem cert_33_15 : checkRange 33 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
