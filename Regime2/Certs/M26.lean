/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 26 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_26_0 : checkRange 26 1 281 = true := by decide +kernel
theorem cert_26_1 : checkRange 26 282 281 = true := by decide +kernel
theorem cert_26_2 : checkRange 26 563 281 = true := by decide +kernel
theorem cert_26_3 : checkRange 26 844 281 = true := by decide +kernel
theorem cert_26_4 : checkRange 26 1125 281 = true := by decide +kernel
theorem cert_26_5 : checkRange 26 1406 281 = true := by decide +kernel
theorem cert_26_6 : checkRange 26 1687 281 = true := by decide +kernel
theorem cert_26_7 : checkRange 26 1968 281 = true := by decide +kernel
theorem cert_26_8 : checkRange 26 2249 281 = true := by decide +kernel
theorem cert_26_9 : checkRange 26 2530 281 = true := by decide +kernel
theorem cert_26_10 : checkRange 26 2811 281 = true := by decide +kernel
theorem cert_26_11 : checkRange 26 3092 281 = true := by decide +kernel
theorem cert_26_12 : checkRange 26 3373 281 = true := by decide +kernel
theorem cert_26_13 : checkRange 26 3654 281 = true := by decide +kernel
theorem cert_26_14 : checkRange 26 3935 281 = true := by decide +kernel
theorem cert_26_15 : checkRange 26 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
