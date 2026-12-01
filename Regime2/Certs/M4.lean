/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 4 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_4_0 : checkRange 4 1 281 = true := by decide +kernel
theorem cert_4_1 : checkRange 4 282 281 = true := by decide +kernel
theorem cert_4_2 : checkRange 4 563 281 = true := by decide +kernel
theorem cert_4_3 : checkRange 4 844 281 = true := by decide +kernel
theorem cert_4_4 : checkRange 4 1125 281 = true := by decide +kernel
theorem cert_4_5 : checkRange 4 1406 281 = true := by decide +kernel
theorem cert_4_6 : checkRange 4 1687 281 = true := by decide +kernel
theorem cert_4_7 : checkRange 4 1968 281 = true := by decide +kernel
theorem cert_4_8 : checkRange 4 2249 281 = true := by decide +kernel
theorem cert_4_9 : checkRange 4 2530 281 = true := by decide +kernel
theorem cert_4_10 : checkRange 4 2811 281 = true := by decide +kernel
theorem cert_4_11 : checkRange 4 3092 281 = true := by decide +kernel
theorem cert_4_12 : checkRange 4 3373 281 = true := by decide +kernel
theorem cert_4_13 : checkRange 4 3654 281 = true := by decide +kernel
theorem cert_4_14 : checkRange 4 3935 281 = true := by decide +kernel
theorem cert_4_15 : checkRange 4 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
