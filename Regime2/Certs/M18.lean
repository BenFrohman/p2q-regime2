/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 18 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_18_0 : checkRange 18 1 281 = true := by decide +kernel
theorem cert_18_1 : checkRange 18 282 281 = true := by decide +kernel
theorem cert_18_2 : checkRange 18 563 281 = true := by decide +kernel
theorem cert_18_3 : checkRange 18 844 281 = true := by decide +kernel
theorem cert_18_4 : checkRange 18 1125 281 = true := by decide +kernel
theorem cert_18_5 : checkRange 18 1406 281 = true := by decide +kernel
theorem cert_18_6 : checkRange 18 1687 281 = true := by decide +kernel
theorem cert_18_7 : checkRange 18 1968 281 = true := by decide +kernel
theorem cert_18_8 : checkRange 18 2249 281 = true := by decide +kernel
theorem cert_18_9 : checkRange 18 2530 281 = true := by decide +kernel
theorem cert_18_10 : checkRange 18 2811 281 = true := by decide +kernel
theorem cert_18_11 : checkRange 18 3092 281 = true := by decide +kernel
theorem cert_18_12 : checkRange 18 3373 281 = true := by decide +kernel
theorem cert_18_13 : checkRange 18 3654 281 = true := by decide +kernel
theorem cert_18_14 : checkRange 18 3935 281 = true := by decide +kernel
theorem cert_18_15 : checkRange 18 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
