/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 9 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_9_0 : checkRange 9 1 281 = true := by decide +kernel
theorem cert_9_1 : checkRange 9 282 281 = true := by decide +kernel
theorem cert_9_2 : checkRange 9 563 281 = true := by decide +kernel
theorem cert_9_3 : checkRange 9 844 281 = true := by decide +kernel
theorem cert_9_4 : checkRange 9 1125 281 = true := by decide +kernel
theorem cert_9_5 : checkRange 9 1406 281 = true := by decide +kernel
theorem cert_9_6 : checkRange 9 1687 281 = true := by decide +kernel
theorem cert_9_7 : checkRange 9 1968 281 = true := by decide +kernel
theorem cert_9_8 : checkRange 9 2249 281 = true := by decide +kernel
theorem cert_9_9 : checkRange 9 2530 281 = true := by decide +kernel
theorem cert_9_10 : checkRange 9 2811 281 = true := by decide +kernel
theorem cert_9_11 : checkRange 9 3092 281 = true := by decide +kernel
theorem cert_9_12 : checkRange 9 3373 281 = true := by decide +kernel
theorem cert_9_13 : checkRange 9 3654 281 = true := by decide +kernel
theorem cert_9_14 : checkRange 9 3935 281 = true := by decide +kernel
theorem cert_9_15 : checkRange 9 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
