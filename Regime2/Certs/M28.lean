/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 28 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_28_0 : checkRange 28 1 281 = true := by decide +kernel
theorem cert_28_1 : checkRange 28 282 281 = true := by decide +kernel
theorem cert_28_2 : checkRange 28 563 281 = true := by decide +kernel
theorem cert_28_3 : checkRange 28 844 281 = true := by decide +kernel
theorem cert_28_4 : checkRange 28 1125 281 = true := by decide +kernel
theorem cert_28_5 : checkRange 28 1406 281 = true := by decide +kernel
theorem cert_28_6 : checkRange 28 1687 281 = true := by decide +kernel
theorem cert_28_7 : checkRange 28 1968 281 = true := by decide +kernel
theorem cert_28_8 : checkRange 28 2249 281 = true := by decide +kernel
theorem cert_28_9 : checkRange 28 2530 281 = true := by decide +kernel
theorem cert_28_10 : checkRange 28 2811 281 = true := by decide +kernel
theorem cert_28_11 : checkRange 28 3092 281 = true := by decide +kernel
theorem cert_28_12 : checkRange 28 3373 281 = true := by decide +kernel
theorem cert_28_13 : checkRange 28 3654 281 = true := by decide +kernel
theorem cert_28_14 : checkRange 28 3935 281 = true := by decide +kernel
theorem cert_28_15 : checkRange 28 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
