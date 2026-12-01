/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 10 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_10_0 : checkRange 10 1 281 = true := by decide +kernel
theorem cert_10_1 : checkRange 10 282 281 = true := by decide +kernel
theorem cert_10_2 : checkRange 10 563 281 = true := by decide +kernel
theorem cert_10_3 : checkRange 10 844 281 = true := by decide +kernel
theorem cert_10_4 : checkRange 10 1125 281 = true := by decide +kernel
theorem cert_10_5 : checkRange 10 1406 281 = true := by decide +kernel
theorem cert_10_6 : checkRange 10 1687 281 = true := by decide +kernel
theorem cert_10_7 : checkRange 10 1968 281 = true := by decide +kernel
theorem cert_10_8 : checkRange 10 2249 281 = true := by decide +kernel
theorem cert_10_9 : checkRange 10 2530 281 = true := by decide +kernel
theorem cert_10_10 : checkRange 10 2811 281 = true := by decide +kernel
theorem cert_10_11 : checkRange 10 3092 281 = true := by decide +kernel
theorem cert_10_12 : checkRange 10 3373 281 = true := by decide +kernel
theorem cert_10_13 : checkRange 10 3654 281 = true := by decide +kernel
theorem cert_10_14 : checkRange 10 3935 281 = true := by decide +kernel
theorem cert_10_15 : checkRange 10 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
