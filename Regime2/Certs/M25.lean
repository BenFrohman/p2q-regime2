/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 25 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_25_0 : checkRange 25 1 281 = true := by decide +kernel
theorem cert_25_1 : checkRange 25 282 281 = true := by decide +kernel
theorem cert_25_2 : checkRange 25 563 281 = true := by decide +kernel
theorem cert_25_3 : checkRange 25 844 281 = true := by decide +kernel
theorem cert_25_4 : checkRange 25 1125 281 = true := by decide +kernel
theorem cert_25_5 : checkRange 25 1406 281 = true := by decide +kernel
theorem cert_25_6 : checkRange 25 1687 281 = true := by decide +kernel
theorem cert_25_7 : checkRange 25 1968 281 = true := by decide +kernel
theorem cert_25_8 : checkRange 25 2249 281 = true := by decide +kernel
theorem cert_25_9 : checkRange 25 2530 281 = true := by decide +kernel
theorem cert_25_10 : checkRange 25 2811 281 = true := by decide +kernel
theorem cert_25_11 : checkRange 25 3092 281 = true := by decide +kernel
theorem cert_25_12 : checkRange 25 3373 281 = true := by decide +kernel
theorem cert_25_13 : checkRange 25 3654 281 = true := by decide +kernel
theorem cert_25_14 : checkRange 25 3935 281 = true := by decide +kernel
theorem cert_25_15 : checkRange 25 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
