/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 29 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_29_0 : checkRange 29 1 281 = true := by decide +kernel
theorem cert_29_1 : checkRange 29 282 281 = true := by decide +kernel
theorem cert_29_2 : checkRange 29 563 281 = true := by decide +kernel
theorem cert_29_3 : checkRange 29 844 281 = true := by decide +kernel
theorem cert_29_4 : checkRange 29 1125 281 = true := by decide +kernel
theorem cert_29_5 : checkRange 29 1406 281 = true := by decide +kernel
theorem cert_29_6 : checkRange 29 1687 281 = true := by decide +kernel
theorem cert_29_7 : checkRange 29 1968 281 = true := by decide +kernel
theorem cert_29_8 : checkRange 29 2249 281 = true := by decide +kernel
theorem cert_29_9 : checkRange 29 2530 281 = true := by decide +kernel
theorem cert_29_10 : checkRange 29 2811 281 = true := by decide +kernel
theorem cert_29_11 : checkRange 29 3092 281 = true := by decide +kernel
theorem cert_29_12 : checkRange 29 3373 281 = true := by decide +kernel
theorem cert_29_13 : checkRange 29 3654 281 = true := by decide +kernel
theorem cert_29_14 : checkRange 29 3935 281 = true := by decide +kernel
theorem cert_29_15 : checkRange 29 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
