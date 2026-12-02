/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 24 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_24_0 : checkRange 24 1 281 = true := by decide +kernel
theorem cert_24_1 : checkRange 24 282 281 = true := by decide +kernel
theorem cert_24_2 : checkRange 24 563 281 = true := by decide +kernel
theorem cert_24_3 : checkRange 24 844 281 = true := by decide +kernel
theorem cert_24_4 : checkRange 24 1125 281 = true := by decide +kernel
theorem cert_24_5 : checkRange 24 1406 281 = true := by decide +kernel
theorem cert_24_6 : checkRange 24 1687 281 = true := by decide +kernel
theorem cert_24_7 : checkRange 24 1968 281 = true := by decide +kernel
theorem cert_24_8 : checkRange 24 2249 281 = true := by decide +kernel
theorem cert_24_9 : checkRange 24 2530 281 = true := by decide +kernel
theorem cert_24_10 : checkRange 24 2811 281 = true := by decide +kernel
theorem cert_24_11 : checkRange 24 3092 281 = true := by decide +kernel
theorem cert_24_12 : checkRange 24 3373 281 = true := by decide +kernel
theorem cert_24_13 : checkRange 24 3654 281 = true := by decide +kernel
theorem cert_24_14 : checkRange 24 3935 281 = true := by decide +kernel
theorem cert_24_15 : checkRange 24 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
