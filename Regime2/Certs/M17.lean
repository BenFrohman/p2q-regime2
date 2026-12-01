/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 17 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_17_0 : checkRange 17 1 281 = true := by decide +kernel
theorem cert_17_1 : checkRange 17 282 281 = true := by decide +kernel
theorem cert_17_2 : checkRange 17 563 281 = true := by decide +kernel
theorem cert_17_3 : checkRange 17 844 281 = true := by decide +kernel
theorem cert_17_4 : checkRange 17 1125 281 = true := by decide +kernel
theorem cert_17_5 : checkRange 17 1406 281 = true := by decide +kernel
theorem cert_17_6 : checkRange 17 1687 281 = true := by decide +kernel
theorem cert_17_7 : checkRange 17 1968 281 = true := by decide +kernel
theorem cert_17_8 : checkRange 17 2249 281 = true := by decide +kernel
theorem cert_17_9 : checkRange 17 2530 281 = true := by decide +kernel
theorem cert_17_10 : checkRange 17 2811 281 = true := by decide +kernel
theorem cert_17_11 : checkRange 17 3092 281 = true := by decide +kernel
theorem cert_17_12 : checkRange 17 3373 281 = true := by decide +kernel
theorem cert_17_13 : checkRange 17 3654 281 = true := by decide +kernel
theorem cert_17_14 : checkRange 17 3935 281 = true := by decide +kernel
theorem cert_17_15 : checkRange 17 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
