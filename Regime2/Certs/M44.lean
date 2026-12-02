/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 44 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_44_0 : checkRange 44 1 281 = true := by decide +kernel
theorem cert_44_1 : checkRange 44 282 281 = true := by decide +kernel
theorem cert_44_2 : checkRange 44 563 281 = true := by decide +kernel
theorem cert_44_3 : checkRange 44 844 281 = true := by decide +kernel
theorem cert_44_4 : checkRange 44 1125 281 = true := by decide +kernel
theorem cert_44_5 : checkRange 44 1406 281 = true := by decide +kernel
theorem cert_44_6 : checkRange 44 1687 281 = true := by decide +kernel
theorem cert_44_7 : checkRange 44 1968 281 = true := by decide +kernel
theorem cert_44_8 : checkRange 44 2249 281 = true := by decide +kernel
theorem cert_44_9 : checkRange 44 2530 281 = true := by decide +kernel
theorem cert_44_10 : checkRange 44 2811 281 = true := by decide +kernel
theorem cert_44_11 : checkRange 44 3092 281 = true := by decide +kernel
theorem cert_44_12 : checkRange 44 3373 281 = true := by decide +kernel
theorem cert_44_13 : checkRange 44 3654 281 = true := by decide +kernel
theorem cert_44_14 : checkRange 44 3935 281 = true := by decide +kernel
theorem cert_44_15 : checkRange 44 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
