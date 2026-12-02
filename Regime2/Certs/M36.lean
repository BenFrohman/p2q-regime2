/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 36 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_36_0 : checkRange 36 1 281 = true := by decide +kernel
theorem cert_36_1 : checkRange 36 282 281 = true := by decide +kernel
theorem cert_36_2 : checkRange 36 563 281 = true := by decide +kernel
theorem cert_36_3 : checkRange 36 844 281 = true := by decide +kernel
theorem cert_36_4 : checkRange 36 1125 281 = true := by decide +kernel
theorem cert_36_5 : checkRange 36 1406 281 = true := by decide +kernel
theorem cert_36_6 : checkRange 36 1687 281 = true := by decide +kernel
theorem cert_36_7 : checkRange 36 1968 281 = true := by decide +kernel
theorem cert_36_8 : checkRange 36 2249 281 = true := by decide +kernel
theorem cert_36_9 : checkRange 36 2530 281 = true := by decide +kernel
theorem cert_36_10 : checkRange 36 2811 281 = true := by decide +kernel
theorem cert_36_11 : checkRange 36 3092 281 = true := by decide +kernel
theorem cert_36_12 : checkRange 36 3373 281 = true := by decide +kernel
theorem cert_36_13 : checkRange 36 3654 281 = true := by decide +kernel
theorem cert_36_14 : checkRange 36 3935 281 = true := by decide +kernel
theorem cert_36_15 : checkRange 36 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
