/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 20 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_20_0 : checkRange 20 1 281 = true := by decide +kernel
theorem cert_20_1 : checkRange 20 282 281 = true := by decide +kernel
theorem cert_20_2 : checkRange 20 563 281 = true := by decide +kernel
theorem cert_20_3 : checkRange 20 844 281 = true := by decide +kernel
theorem cert_20_4 : checkRange 20 1125 281 = true := by decide +kernel
theorem cert_20_5 : checkRange 20 1406 281 = true := by decide +kernel
theorem cert_20_6 : checkRange 20 1687 281 = true := by decide +kernel
theorem cert_20_7 : checkRange 20 1968 281 = true := by decide +kernel
theorem cert_20_8 : checkRange 20 2249 281 = true := by decide +kernel
theorem cert_20_9 : checkRange 20 2530 281 = true := by decide +kernel
theorem cert_20_10 : checkRange 20 2811 281 = true := by decide +kernel
theorem cert_20_11 : checkRange 20 3092 281 = true := by decide +kernel
theorem cert_20_12 : checkRange 20 3373 281 = true := by decide +kernel
theorem cert_20_13 : checkRange 20 3654 281 = true := by decide +kernel
theorem cert_20_14 : checkRange 20 3935 281 = true := by decide +kernel
theorem cert_20_15 : checkRange 20 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
