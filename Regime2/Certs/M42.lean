/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 42 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_42_0 : checkRange 42 1 281 = true := by decide +kernel
theorem cert_42_1 : checkRange 42 282 281 = true := by decide +kernel
theorem cert_42_2 : checkRange 42 563 281 = true := by decide +kernel
theorem cert_42_3 : checkRange 42 844 281 = true := by decide +kernel
theorem cert_42_4 : checkRange 42 1125 281 = true := by decide +kernel
theorem cert_42_5 : checkRange 42 1406 281 = true := by decide +kernel
theorem cert_42_6 : checkRange 42 1687 281 = true := by decide +kernel
theorem cert_42_7 : checkRange 42 1968 281 = true := by decide +kernel
theorem cert_42_8 : checkRange 42 2249 281 = true := by decide +kernel
theorem cert_42_9 : checkRange 42 2530 281 = true := by decide +kernel
theorem cert_42_10 : checkRange 42 2811 281 = true := by decide +kernel
theorem cert_42_11 : checkRange 42 3092 281 = true := by decide +kernel
theorem cert_42_12 : checkRange 42 3373 281 = true := by decide +kernel
theorem cert_42_13 : checkRange 42 3654 281 = true := by decide +kernel
theorem cert_42_14 : checkRange 42 3935 281 = true := by decide +kernel
theorem cert_42_15 : checkRange 42 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
