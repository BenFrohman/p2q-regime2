/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 35 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_35_0 : checkRange 35 1 281 = true := by decide +kernel
theorem cert_35_1 : checkRange 35 282 281 = true := by decide +kernel
theorem cert_35_2 : checkRange 35 563 281 = true := by decide +kernel
theorem cert_35_3 : checkRange 35 844 281 = true := by decide +kernel
theorem cert_35_4 : checkRange 35 1125 281 = true := by decide +kernel
theorem cert_35_5 : checkRange 35 1406 281 = true := by decide +kernel
theorem cert_35_6 : checkRange 35 1687 281 = true := by decide +kernel
theorem cert_35_7 : checkRange 35 1968 281 = true := by decide +kernel
theorem cert_35_8 : checkRange 35 2249 281 = true := by decide +kernel
theorem cert_35_9 : checkRange 35 2530 281 = true := by decide +kernel
theorem cert_35_10 : checkRange 35 2811 281 = true := by decide +kernel
theorem cert_35_11 : checkRange 35 3092 281 = true := by decide +kernel
theorem cert_35_12 : checkRange 35 3373 281 = true := by decide +kernel
theorem cert_35_13 : checkRange 35 3654 281 = true := by decide +kernel
theorem cert_35_14 : checkRange 35 3935 281 = true := by decide +kernel
theorem cert_35_15 : checkRange 35 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
