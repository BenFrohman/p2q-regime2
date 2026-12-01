/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 6 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_6_0 : checkRange 6 1 281 = true := by decide +kernel
theorem cert_6_1 : checkRange 6 282 281 = true := by decide +kernel
theorem cert_6_2 : checkRange 6 563 281 = true := by decide +kernel
theorem cert_6_3 : checkRange 6 844 281 = true := by decide +kernel
theorem cert_6_4 : checkRange 6 1125 281 = true := by decide +kernel
theorem cert_6_5 : checkRange 6 1406 281 = true := by decide +kernel
theorem cert_6_6 : checkRange 6 1687 281 = true := by decide +kernel
theorem cert_6_7 : checkRange 6 1968 281 = true := by decide +kernel
theorem cert_6_8 : checkRange 6 2249 281 = true := by decide +kernel
theorem cert_6_9 : checkRange 6 2530 281 = true := by decide +kernel
theorem cert_6_10 : checkRange 6 2811 281 = true := by decide +kernel
theorem cert_6_11 : checkRange 6 3092 281 = true := by decide +kernel
theorem cert_6_12 : checkRange 6 3373 281 = true := by decide +kernel
theorem cert_6_13 : checkRange 6 3654 281 = true := by decide +kernel
theorem cert_6_14 : checkRange 6 3935 281 = true := by decide +kernel
theorem cert_6_15 : checkRange 6 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
