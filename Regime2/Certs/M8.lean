/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 8 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_8_0 : checkRange 8 1 281 = true := by decide +kernel
theorem cert_8_1 : checkRange 8 282 281 = true := by decide +kernel
theorem cert_8_2 : checkRange 8 563 281 = true := by decide +kernel
theorem cert_8_3 : checkRange 8 844 281 = true := by decide +kernel
theorem cert_8_4 : checkRange 8 1125 281 = true := by decide +kernel
theorem cert_8_5 : checkRange 8 1406 281 = true := by decide +kernel
theorem cert_8_6 : checkRange 8 1687 281 = true := by decide +kernel
theorem cert_8_7 : checkRange 8 1968 281 = true := by decide +kernel
theorem cert_8_8 : checkRange 8 2249 281 = true := by decide +kernel
theorem cert_8_9 : checkRange 8 2530 281 = true := by decide +kernel
theorem cert_8_10 : checkRange 8 2811 281 = true := by decide +kernel
theorem cert_8_11 : checkRange 8 3092 281 = true := by decide +kernel
theorem cert_8_12 : checkRange 8 3373 281 = true := by decide +kernel
theorem cert_8_13 : checkRange 8 3654 281 = true := by decide +kernel
theorem cert_8_14 : checkRange 8 3935 281 = true := by decide +kernel
theorem cert_8_15 : checkRange 8 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
