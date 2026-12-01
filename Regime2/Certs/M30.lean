/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 30 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_30_0 : checkRange 30 1 281 = true := by decide +kernel
theorem cert_30_1 : checkRange 30 282 281 = true := by decide +kernel
theorem cert_30_2 : checkRange 30 563 281 = true := by decide +kernel
theorem cert_30_3 : checkRange 30 844 281 = true := by decide +kernel
theorem cert_30_4 : checkRange 30 1125 281 = true := by decide +kernel
theorem cert_30_5 : checkRange 30 1406 281 = true := by decide +kernel
theorem cert_30_6 : checkRange 30 1687 281 = true := by decide +kernel
theorem cert_30_7 : checkRange 30 1968 281 = true := by decide +kernel
theorem cert_30_8 : checkRange 30 2249 281 = true := by decide +kernel
theorem cert_30_9 : checkRange 30 2530 281 = true := by decide +kernel
theorem cert_30_10 : checkRange 30 2811 281 = true := by decide +kernel
theorem cert_30_11 : checkRange 30 3092 281 = true := by decide +kernel
theorem cert_30_12 : checkRange 30 3373 281 = true := by decide +kernel
theorem cert_30_13 : checkRange 30 3654 281 = true := by decide +kernel
theorem cert_30_14 : checkRange 30 3935 281 = true := by decide +kernel
theorem cert_30_15 : checkRange 30 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
