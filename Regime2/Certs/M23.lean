/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 23 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_23_0 : checkRange 23 1 281 = true := by decide +kernel
theorem cert_23_1 : checkRange 23 282 281 = true := by decide +kernel
theorem cert_23_2 : checkRange 23 563 281 = true := by decide +kernel
theorem cert_23_3 : checkRange 23 844 281 = true := by decide +kernel
theorem cert_23_4 : checkRange 23 1125 281 = true := by decide +kernel
theorem cert_23_5 : checkRange 23 1406 281 = true := by decide +kernel
theorem cert_23_6 : checkRange 23 1687 281 = true := by decide +kernel
theorem cert_23_7 : checkRange 23 1968 281 = true := by decide +kernel
theorem cert_23_8 : checkRange 23 2249 281 = true := by decide +kernel
theorem cert_23_9 : checkRange 23 2530 281 = true := by decide +kernel
theorem cert_23_10 : checkRange 23 2811 281 = true := by decide +kernel
theorem cert_23_11 : checkRange 23 3092 281 = true := by decide +kernel
theorem cert_23_12 : checkRange 23 3373 281 = true := by decide +kernel
theorem cert_23_13 : checkRange 23 3654 281 = true := by decide +kernel
theorem cert_23_14 : checkRange 23 3935 281 = true := by decide +kernel
theorem cert_23_15 : checkRange 23 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
