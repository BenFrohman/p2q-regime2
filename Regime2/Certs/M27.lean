/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 27 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_27_0 : checkRange 27 1 281 = true := by decide +kernel
theorem cert_27_1 : checkRange 27 282 281 = true := by decide +kernel
theorem cert_27_2 : checkRange 27 563 281 = true := by decide +kernel
theorem cert_27_3 : checkRange 27 844 281 = true := by decide +kernel
theorem cert_27_4 : checkRange 27 1125 281 = true := by decide +kernel
theorem cert_27_5 : checkRange 27 1406 281 = true := by decide +kernel
theorem cert_27_6 : checkRange 27 1687 281 = true := by decide +kernel
theorem cert_27_7 : checkRange 27 1968 281 = true := by decide +kernel
theorem cert_27_8 : checkRange 27 2249 281 = true := by decide +kernel
theorem cert_27_9 : checkRange 27 2530 281 = true := by decide +kernel
theorem cert_27_10 : checkRange 27 2811 281 = true := by decide +kernel
theorem cert_27_11 : checkRange 27 3092 281 = true := by decide +kernel
theorem cert_27_12 : checkRange 27 3373 281 = true := by decide +kernel
theorem cert_27_13 : checkRange 27 3654 281 = true := by decide +kernel
theorem cert_27_14 : checkRange 27 3935 281 = true := by decide +kernel
theorem cert_27_15 : checkRange 27 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
