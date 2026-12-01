/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 3 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_3_0 : checkRange 3 1 281 = true := by decide +kernel
theorem cert_3_1 : checkRange 3 282 281 = true := by decide +kernel
theorem cert_3_2 : checkRange 3 563 281 = true := by decide +kernel
theorem cert_3_3 : checkRange 3 844 281 = true := by decide +kernel
theorem cert_3_4 : checkRange 3 1125 281 = true := by decide +kernel
theorem cert_3_5 : checkRange 3 1406 281 = true := by decide +kernel
theorem cert_3_6 : checkRange 3 1687 281 = true := by decide +kernel
theorem cert_3_7 : checkRange 3 1968 281 = true := by decide +kernel
theorem cert_3_8 : checkRange 3 2249 281 = true := by decide +kernel
theorem cert_3_9 : checkRange 3 2530 281 = true := by decide +kernel
theorem cert_3_10 : checkRange 3 2811 281 = true := by decide +kernel
theorem cert_3_11 : checkRange 3 3092 281 = true := by decide +kernel
theorem cert_3_12 : checkRange 3 3373 281 = true := by decide +kernel
theorem cert_3_13 : checkRange 3 3654 281 = true := by decide +kernel
theorem cert_3_14 : checkRange 3 3935 281 = true := by decide +kernel
theorem cert_3_15 : checkRange 3 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
