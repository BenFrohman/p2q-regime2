/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 13 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_13_0 : checkRange 13 1 281 = true := by decide +kernel
theorem cert_13_1 : checkRange 13 282 281 = true := by decide +kernel
theorem cert_13_2 : checkRange 13 563 281 = true := by decide +kernel
theorem cert_13_3 : checkRange 13 844 281 = true := by decide +kernel
theorem cert_13_4 : checkRange 13 1125 281 = true := by decide +kernel
theorem cert_13_5 : checkRange 13 1406 281 = true := by decide +kernel
theorem cert_13_6 : checkRange 13 1687 281 = true := by decide +kernel
theorem cert_13_7 : checkRange 13 1968 281 = true := by decide +kernel
theorem cert_13_8 : checkRange 13 2249 281 = true := by decide +kernel
theorem cert_13_9 : checkRange 13 2530 281 = true := by decide +kernel
theorem cert_13_10 : checkRange 13 2811 281 = true := by decide +kernel
theorem cert_13_11 : checkRange 13 3092 281 = true := by decide +kernel
theorem cert_13_12 : checkRange 13 3373 281 = true := by decide +kernel
theorem cert_13_13 : checkRange 13 3654 281 = true := by decide +kernel
theorem cert_13_14 : checkRange 13 3935 281 = true := by decide +kernel
theorem cert_13_15 : checkRange 13 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
