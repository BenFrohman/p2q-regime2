/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 2 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_2_0 : checkRange 2 1 281 = true := by decide +kernel
theorem cert_2_1 : checkRange 2 282 281 = true := by decide +kernel
theorem cert_2_2 : checkRange 2 563 281 = true := by decide +kernel
theorem cert_2_3 : checkRange 2 844 281 = true := by decide +kernel
theorem cert_2_4 : checkRange 2 1125 281 = true := by decide +kernel
theorem cert_2_5 : checkRange 2 1406 281 = true := by decide +kernel
theorem cert_2_6 : checkRange 2 1687 281 = true := by decide +kernel
theorem cert_2_7 : checkRange 2 1968 281 = true := by decide +kernel
theorem cert_2_8 : checkRange 2 2249 281 = true := by decide +kernel
theorem cert_2_9 : checkRange 2 2530 281 = true := by decide +kernel
theorem cert_2_10 : checkRange 2 2811 281 = true := by decide +kernel
theorem cert_2_11 : checkRange 2 3092 281 = true := by decide +kernel
theorem cert_2_12 : checkRange 2 3373 281 = true := by decide +kernel
theorem cert_2_13 : checkRange 2 3654 281 = true := by decide +kernel
theorem cert_2_14 : checkRange 2 3935 281 = true := by decide +kernel
theorem cert_2_15 : checkRange 2 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
