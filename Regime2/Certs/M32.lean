/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 32 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_32_0 : checkRange 32 1 281 = true := by decide +kernel
theorem cert_32_1 : checkRange 32 282 281 = true := by decide +kernel
theorem cert_32_2 : checkRange 32 563 281 = true := by decide +kernel
theorem cert_32_3 : checkRange 32 844 281 = true := by decide +kernel
theorem cert_32_4 : checkRange 32 1125 281 = true := by decide +kernel
theorem cert_32_5 : checkRange 32 1406 281 = true := by decide +kernel
theorem cert_32_6 : checkRange 32 1687 281 = true := by decide +kernel
theorem cert_32_7 : checkRange 32 1968 281 = true := by decide +kernel
theorem cert_32_8 : checkRange 32 2249 281 = true := by decide +kernel
theorem cert_32_9 : checkRange 32 2530 281 = true := by decide +kernel
theorem cert_32_10 : checkRange 32 2811 281 = true := by decide +kernel
theorem cert_32_11 : checkRange 32 3092 281 = true := by decide +kernel
theorem cert_32_12 : checkRange 32 3373 281 = true := by decide +kernel
theorem cert_32_13 : checkRange 32 3654 281 = true := by decide +kernel
theorem cert_32_14 : checkRange 32 3935 281 = true := by decide +kernel
theorem cert_32_15 : checkRange 32 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
