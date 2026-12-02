/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 19 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_19_0 : checkRange 19 1 281 = true := by decide +kernel
theorem cert_19_1 : checkRange 19 282 281 = true := by decide +kernel
theorem cert_19_2 : checkRange 19 563 281 = true := by decide +kernel
theorem cert_19_3 : checkRange 19 844 281 = true := by decide +kernel
theorem cert_19_4 : checkRange 19 1125 281 = true := by decide +kernel
theorem cert_19_5 : checkRange 19 1406 281 = true := by decide +kernel
theorem cert_19_6 : checkRange 19 1687 281 = true := by decide +kernel
theorem cert_19_7 : checkRange 19 1968 281 = true := by decide +kernel
theorem cert_19_8 : checkRange 19 2249 281 = true := by decide +kernel
theorem cert_19_9 : checkRange 19 2530 281 = true := by decide +kernel
theorem cert_19_10 : checkRange 19 2811 281 = true := by decide +kernel
theorem cert_19_11 : checkRange 19 3092 281 = true := by decide +kernel
theorem cert_19_12 : checkRange 19 3373 281 = true := by decide +kernel
theorem cert_19_13 : checkRange 19 3654 281 = true := by decide +kernel
theorem cert_19_14 : checkRange 19 3935 281 = true := by decide +kernel
theorem cert_19_15 : checkRange 19 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
