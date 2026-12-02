/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 12 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_12_0 : checkRange 12 1 281 = true := by decide +kernel
theorem cert_12_1 : checkRange 12 282 281 = true := by decide +kernel
theorem cert_12_2 : checkRange 12 563 281 = true := by decide +kernel
theorem cert_12_3 : checkRange 12 844 281 = true := by decide +kernel
theorem cert_12_4 : checkRange 12 1125 281 = true := by decide +kernel
theorem cert_12_5 : checkRange 12 1406 281 = true := by decide +kernel
theorem cert_12_6 : checkRange 12 1687 281 = true := by decide +kernel
theorem cert_12_7 : checkRange 12 1968 281 = true := by decide +kernel
theorem cert_12_8 : checkRange 12 2249 281 = true := by decide +kernel
theorem cert_12_9 : checkRange 12 2530 281 = true := by decide +kernel
theorem cert_12_10 : checkRange 12 2811 281 = true := by decide +kernel
theorem cert_12_11 : checkRange 12 3092 281 = true := by decide +kernel
theorem cert_12_12 : checkRange 12 3373 281 = true := by decide +kernel
theorem cert_12_13 : checkRange 12 3654 281 = true := by decide +kernel
theorem cert_12_14 : checkRange 12 3935 281 = true := by decide +kernel
theorem cert_12_15 : checkRange 12 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
