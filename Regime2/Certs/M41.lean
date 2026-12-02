/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 41 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_41_0 : checkRange 41 1 281 = true := by decide +kernel
theorem cert_41_1 : checkRange 41 282 281 = true := by decide +kernel
theorem cert_41_2 : checkRange 41 563 281 = true := by decide +kernel
theorem cert_41_3 : checkRange 41 844 281 = true := by decide +kernel
theorem cert_41_4 : checkRange 41 1125 281 = true := by decide +kernel
theorem cert_41_5 : checkRange 41 1406 281 = true := by decide +kernel
theorem cert_41_6 : checkRange 41 1687 281 = true := by decide +kernel
theorem cert_41_7 : checkRange 41 1968 281 = true := by decide +kernel
theorem cert_41_8 : checkRange 41 2249 281 = true := by decide +kernel
theorem cert_41_9 : checkRange 41 2530 281 = true := by decide +kernel
theorem cert_41_10 : checkRange 41 2811 281 = true := by decide +kernel
theorem cert_41_11 : checkRange 41 3092 281 = true := by decide +kernel
theorem cert_41_12 : checkRange 41 3373 281 = true := by decide +kernel
theorem cert_41_13 : checkRange 41 3654 281 = true := by decide +kernel
theorem cert_41_14 : checkRange 41 3935 281 = true := by decide +kernel
theorem cert_41_15 : checkRange 41 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
