/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 21 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_21_0 : checkRange 21 1 281 = true := by decide +kernel
theorem cert_21_1 : checkRange 21 282 281 = true := by decide +kernel
theorem cert_21_2 : checkRange 21 563 281 = true := by decide +kernel
theorem cert_21_3 : checkRange 21 844 281 = true := by decide +kernel
theorem cert_21_4 : checkRange 21 1125 281 = true := by decide +kernel
theorem cert_21_5 : checkRange 21 1406 281 = true := by decide +kernel
theorem cert_21_6 : checkRange 21 1687 281 = true := by decide +kernel
theorem cert_21_7 : checkRange 21 1968 281 = true := by decide +kernel
theorem cert_21_8 : checkRange 21 2249 281 = true := by decide +kernel
theorem cert_21_9 : checkRange 21 2530 281 = true := by decide +kernel
theorem cert_21_10 : checkRange 21 2811 281 = true := by decide +kernel
theorem cert_21_11 : checkRange 21 3092 281 = true := by decide +kernel
theorem cert_21_12 : checkRange 21 3373 281 = true := by decide +kernel
theorem cert_21_13 : checkRange 21 3654 281 = true := by decide +kernel
theorem cert_21_14 : checkRange 21 3935 281 = true := by decide +kernel
theorem cert_21_15 : checkRange 21 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
