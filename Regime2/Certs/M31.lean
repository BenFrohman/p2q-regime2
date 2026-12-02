/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 31 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_31_0 : checkRange 31 1 281 = true := by decide +kernel
theorem cert_31_1 : checkRange 31 282 281 = true := by decide +kernel
theorem cert_31_2 : checkRange 31 563 281 = true := by decide +kernel
theorem cert_31_3 : checkRange 31 844 281 = true := by decide +kernel
theorem cert_31_4 : checkRange 31 1125 281 = true := by decide +kernel
theorem cert_31_5 : checkRange 31 1406 281 = true := by decide +kernel
theorem cert_31_6 : checkRange 31 1687 281 = true := by decide +kernel
theorem cert_31_7 : checkRange 31 1968 281 = true := by decide +kernel
theorem cert_31_8 : checkRange 31 2249 281 = true := by decide +kernel
theorem cert_31_9 : checkRange 31 2530 281 = true := by decide +kernel
theorem cert_31_10 : checkRange 31 2811 281 = true := by decide +kernel
theorem cert_31_11 : checkRange 31 3092 281 = true := by decide +kernel
theorem cert_31_12 : checkRange 31 3373 281 = true := by decide +kernel
theorem cert_31_13 : checkRange 31 3654 281 = true := by decide +kernel
theorem cert_31_14 : checkRange 31 3935 281 = true := by decide +kernel
theorem cert_31_15 : checkRange 31 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
