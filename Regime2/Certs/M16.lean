/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 16 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_16_0 : checkRange 16 1 281 = true := by decide +kernel
theorem cert_16_1 : checkRange 16 282 281 = true := by decide +kernel
theorem cert_16_2 : checkRange 16 563 281 = true := by decide +kernel
theorem cert_16_3 : checkRange 16 844 281 = true := by decide +kernel
theorem cert_16_4 : checkRange 16 1125 281 = true := by decide +kernel
theorem cert_16_5 : checkRange 16 1406 281 = true := by decide +kernel
theorem cert_16_6 : checkRange 16 1687 281 = true := by decide +kernel
theorem cert_16_7 : checkRange 16 1968 281 = true := by decide +kernel
theorem cert_16_8 : checkRange 16 2249 281 = true := by decide +kernel
theorem cert_16_9 : checkRange 16 2530 281 = true := by decide +kernel
theorem cert_16_10 : checkRange 16 2811 281 = true := by decide +kernel
theorem cert_16_11 : checkRange 16 3092 281 = true := by decide +kernel
theorem cert_16_12 : checkRange 16 3373 281 = true := by decide +kernel
theorem cert_16_13 : checkRange 16 3654 281 = true := by decide +kernel
theorem cert_16_14 : checkRange 16 3935 281 = true := by decide +kernel
theorem cert_16_15 : checkRange 16 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
