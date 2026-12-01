/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 7 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_7_0 : checkRange 7 1 281 = true := by decide +kernel
theorem cert_7_1 : checkRange 7 282 281 = true := by decide +kernel
theorem cert_7_2 : checkRange 7 563 281 = true := by decide +kernel
theorem cert_7_3 : checkRange 7 844 281 = true := by decide +kernel
theorem cert_7_4 : checkRange 7 1125 281 = true := by decide +kernel
theorem cert_7_5 : checkRange 7 1406 281 = true := by decide +kernel
theorem cert_7_6 : checkRange 7 1687 281 = true := by decide +kernel
theorem cert_7_7 : checkRange 7 1968 281 = true := by decide +kernel
theorem cert_7_8 : checkRange 7 2249 281 = true := by decide +kernel
theorem cert_7_9 : checkRange 7 2530 281 = true := by decide +kernel
theorem cert_7_10 : checkRange 7 2811 281 = true := by decide +kernel
theorem cert_7_11 : checkRange 7 3092 281 = true := by decide +kernel
theorem cert_7_12 : checkRange 7 3373 281 = true := by decide +kernel
theorem cert_7_13 : checkRange 7 3654 281 = true := by decide +kernel
theorem cert_7_14 : checkRange 7 3935 281 = true := by decide +kernel
theorem cert_7_15 : checkRange 7 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
