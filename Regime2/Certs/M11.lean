/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 11 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_11_0 : checkRange 11 1 281 = true := by decide +kernel
theorem cert_11_1 : checkRange 11 282 281 = true := by decide +kernel
theorem cert_11_2 : checkRange 11 563 281 = true := by decide +kernel
theorem cert_11_3 : checkRange 11 844 281 = true := by decide +kernel
theorem cert_11_4 : checkRange 11 1125 281 = true := by decide +kernel
theorem cert_11_5 : checkRange 11 1406 281 = true := by decide +kernel
theorem cert_11_6 : checkRange 11 1687 281 = true := by decide +kernel
theorem cert_11_7 : checkRange 11 1968 281 = true := by decide +kernel
theorem cert_11_8 : checkRange 11 2249 281 = true := by decide +kernel
theorem cert_11_9 : checkRange 11 2530 281 = true := by decide +kernel
theorem cert_11_10 : checkRange 11 2811 281 = true := by decide +kernel
theorem cert_11_11 : checkRange 11 3092 281 = true := by decide +kernel
theorem cert_11_12 : checkRange 11 3373 281 = true := by decide +kernel
theorem cert_11_13 : checkRange 11 3654 281 = true := by decide +kernel
theorem cert_11_14 : checkRange 11 3935 281 = true := by decide +kernel
theorem cert_11_15 : checkRange 11 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
