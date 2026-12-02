/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 38 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_38_0 : checkRange 38 1 281 = true := by decide +kernel
theorem cert_38_1 : checkRange 38 282 281 = true := by decide +kernel
theorem cert_38_2 : checkRange 38 563 281 = true := by decide +kernel
theorem cert_38_3 : checkRange 38 844 281 = true := by decide +kernel
theorem cert_38_4 : checkRange 38 1125 281 = true := by decide +kernel
theorem cert_38_5 : checkRange 38 1406 281 = true := by decide +kernel
theorem cert_38_6 : checkRange 38 1687 281 = true := by decide +kernel
theorem cert_38_7 : checkRange 38 1968 281 = true := by decide +kernel
theorem cert_38_8 : checkRange 38 2249 281 = true := by decide +kernel
theorem cert_38_9 : checkRange 38 2530 281 = true := by decide +kernel
theorem cert_38_10 : checkRange 38 2811 281 = true := by decide +kernel
theorem cert_38_11 : checkRange 38 3092 281 = true := by decide +kernel
theorem cert_38_12 : checkRange 38 3373 281 = true := by decide +kernel
theorem cert_38_13 : checkRange 38 3654 281 = true := by decide +kernel
theorem cert_38_14 : checkRange 38 3935 281 = true := by decide +kernel
theorem cert_38_15 : checkRange 38 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
