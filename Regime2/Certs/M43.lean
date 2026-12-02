/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 43 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_43_0 : checkRange 43 1 281 = true := by decide +kernel
theorem cert_43_1 : checkRange 43 282 281 = true := by decide +kernel
theorem cert_43_2 : checkRange 43 563 281 = true := by decide +kernel
theorem cert_43_3 : checkRange 43 844 281 = true := by decide +kernel
theorem cert_43_4 : checkRange 43 1125 281 = true := by decide +kernel
theorem cert_43_5 : checkRange 43 1406 281 = true := by decide +kernel
theorem cert_43_6 : checkRange 43 1687 281 = true := by decide +kernel
theorem cert_43_7 : checkRange 43 1968 281 = true := by decide +kernel
theorem cert_43_8 : checkRange 43 2249 281 = true := by decide +kernel
theorem cert_43_9 : checkRange 43 2530 281 = true := by decide +kernel
theorem cert_43_10 : checkRange 43 2811 281 = true := by decide +kernel
theorem cert_43_11 : checkRange 43 3092 281 = true := by decide +kernel
theorem cert_43_12 : checkRange 43 3373 281 = true := by decide +kernel
theorem cert_43_13 : checkRange 43 3654 281 = true := by decide +kernel
theorem cert_43_14 : checkRange 43 3935 281 = true := by decide +kernel
theorem cert_43_15 : checkRange 43 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
