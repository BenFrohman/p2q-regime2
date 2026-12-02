/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 40 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_40_0 : checkRange 40 1 281 = true := by decide +kernel
theorem cert_40_1 : checkRange 40 282 281 = true := by decide +kernel
theorem cert_40_2 : checkRange 40 563 281 = true := by decide +kernel
theorem cert_40_3 : checkRange 40 844 281 = true := by decide +kernel
theorem cert_40_4 : checkRange 40 1125 281 = true := by decide +kernel
theorem cert_40_5 : checkRange 40 1406 281 = true := by decide +kernel
theorem cert_40_6 : checkRange 40 1687 281 = true := by decide +kernel
theorem cert_40_7 : checkRange 40 1968 281 = true := by decide +kernel
theorem cert_40_8 : checkRange 40 2249 281 = true := by decide +kernel
theorem cert_40_9 : checkRange 40 2530 281 = true := by decide +kernel
theorem cert_40_10 : checkRange 40 2811 281 = true := by decide +kernel
theorem cert_40_11 : checkRange 40 3092 281 = true := by decide +kernel
theorem cert_40_12 : checkRange 40 3373 281 = true := by decide +kernel
theorem cert_40_13 : checkRange 40 3654 281 = true := by decide +kernel
theorem cert_40_14 : checkRange 40 3935 281 = true := by decide +kernel
theorem cert_40_15 : checkRange 40 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
