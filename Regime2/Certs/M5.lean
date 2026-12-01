/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 5 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_5_0 : checkRange 5 1 281 = true := by decide +kernel
theorem cert_5_1 : checkRange 5 282 281 = true := by decide +kernel
theorem cert_5_2 : checkRange 5 563 281 = true := by decide +kernel
theorem cert_5_3 : checkRange 5 844 281 = true := by decide +kernel
theorem cert_5_4 : checkRange 5 1125 281 = true := by decide +kernel
theorem cert_5_5 : checkRange 5 1406 281 = true := by decide +kernel
theorem cert_5_6 : checkRange 5 1687 281 = true := by decide +kernel
theorem cert_5_7 : checkRange 5 1968 281 = true := by decide +kernel
theorem cert_5_8 : checkRange 5 2249 281 = true := by decide +kernel
theorem cert_5_9 : checkRange 5 2530 281 = true := by decide +kernel
theorem cert_5_10 : checkRange 5 2811 281 = true := by decide +kernel
theorem cert_5_11 : checkRange 5 3092 281 = true := by decide +kernel
theorem cert_5_12 : checkRange 5 3373 281 = true := by decide +kernel
theorem cert_5_13 : checkRange 5 3654 281 = true := by decide +kernel
theorem cert_5_14 : checkRange 5 3935 281 = true := by decide +kernel
theorem cert_5_15 : checkRange 5 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
