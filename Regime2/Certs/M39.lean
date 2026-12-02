/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.CheckerDefs

/-! # Finite certificates, m = 39 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

theorem cert_39_0 : checkRange 39 1 281 = true := by decide +kernel
theorem cert_39_1 : checkRange 39 282 281 = true := by decide +kernel
theorem cert_39_2 : checkRange 39 563 281 = true := by decide +kernel
theorem cert_39_3 : checkRange 39 844 281 = true := by decide +kernel
theorem cert_39_4 : checkRange 39 1125 281 = true := by decide +kernel
theorem cert_39_5 : checkRange 39 1406 281 = true := by decide +kernel
theorem cert_39_6 : checkRange 39 1687 281 = true := by decide +kernel
theorem cert_39_7 : checkRange 39 1968 281 = true := by decide +kernel
theorem cert_39_8 : checkRange 39 2249 281 = true := by decide +kernel
theorem cert_39_9 : checkRange 39 2530 281 = true := by decide +kernel
theorem cert_39_10 : checkRange 39 2811 281 = true := by decide +kernel
theorem cert_39_11 : checkRange 39 3092 281 = true := by decide +kernel
theorem cert_39_12 : checkRange 39 3373 281 = true := by decide +kernel
theorem cert_39_13 : checkRange 39 3654 281 = true := by decide +kernel
theorem cert_39_14 : checkRange 39 3935 281 = true := by decide +kernel
theorem cert_39_15 : checkRange 39 4216 277 = true := by decide +kernel

end Conjecture3.Regime2
