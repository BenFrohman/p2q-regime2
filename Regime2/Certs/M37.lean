/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 37 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_37_0 : checkRange 37 1 281 = true := by decide +kernel
theorem cert_37_1 : checkRange 37 282 281 = true := by decide +kernel
theorem cert_37_2 : checkRange 37 563 281 = true := by decide +kernel
theorem cert_37_3 : checkRange 37 844 281 = true := by decide +kernel
theorem cert_37_4 : checkRange 37 1125 281 = true := by decide +kernel
theorem cert_37_5 : checkRange 37 1406 281 = true := by decide +kernel
theorem cert_37_6 : checkRange 37 1687 281 = true := by decide +kernel
theorem cert_37_7 : checkRange 37 1968 281 = true := by decide +kernel
theorem cert_37_8 : checkRange 37 2249 281 = true := by decide +kernel
theorem cert_37_9 : checkRange 37 2530 281 = true := by decide +kernel
theorem cert_37_10 : checkRange 37 2811 281 = true := by decide +kernel
theorem cert_37_11 : checkRange 37 3092 281 = true := by decide +kernel
theorem cert_37_12 : checkRange 37 3373 281 = true := by decide +kernel
theorem cert_37_13 : checkRange 37 3654 281 = true := by decide +kernel
theorem cert_37_14 : checkRange 37 3935 281 = true := by decide +kernel
theorem cert_37_15 : checkRange 37 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
