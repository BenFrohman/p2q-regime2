/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.Checker

/-! # Finite certificates, m = 34..44 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

set_option maxHeartbeats 4000000 in
theorem cert_34_0 : checkRange 34 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_34_1 : checkRange 34 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_34_2 : checkRange 34 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_34_3 : checkRange 34 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_34_4 : checkRange 34 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_34_5 : checkRange 34 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_34_6 : checkRange 34 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_34_7 : checkRange 34 3935 558 = true := by decide +kernel

theorem pairs_34 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 34 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_34_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_34_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_34_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_34_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_34_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_34_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_34_6 d (by omega) (by omega)
  exact of_cert cert_34_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_35_0 : checkRange 35 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_35_1 : checkRange 35 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_35_2 : checkRange 35 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_35_3 : checkRange 35 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_35_4 : checkRange 35 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_35_5 : checkRange 35 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_35_6 : checkRange 35 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_35_7 : checkRange 35 3935 558 = true := by decide +kernel

theorem pairs_35 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 35 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_35_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_35_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_35_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_35_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_35_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_35_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_35_6 d (by omega) (by omega)
  exact of_cert cert_35_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_36_0 : checkRange 36 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_36_1 : checkRange 36 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_36_2 : checkRange 36 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_36_3 : checkRange 36 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_36_4 : checkRange 36 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_36_5 : checkRange 36 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_36_6 : checkRange 36 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_36_7 : checkRange 36 3935 558 = true := by decide +kernel

theorem pairs_36 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 36 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_36_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_36_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_36_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_36_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_36_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_36_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_36_6 d (by omega) (by omega)
  exact of_cert cert_36_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_37_0 : checkRange 37 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_37_1 : checkRange 37 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_37_2 : checkRange 37 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_37_3 : checkRange 37 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_37_4 : checkRange 37 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_37_5 : checkRange 37 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_37_6 : checkRange 37 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_37_7 : checkRange 37 3935 558 = true := by decide +kernel

theorem pairs_37 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 37 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_37_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_37_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_37_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_37_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_37_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_37_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_37_6 d (by omega) (by omega)
  exact of_cert cert_37_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_38_0 : checkRange 38 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_38_1 : checkRange 38 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_38_2 : checkRange 38 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_38_3 : checkRange 38 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_38_4 : checkRange 38 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_38_5 : checkRange 38 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_38_6 : checkRange 38 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_38_7 : checkRange 38 3935 558 = true := by decide +kernel

theorem pairs_38 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 38 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_38_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_38_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_38_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_38_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_38_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_38_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_38_6 d (by omega) (by omega)
  exact of_cert cert_38_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_39_0 : checkRange 39 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_39_1 : checkRange 39 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_39_2 : checkRange 39 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_39_3 : checkRange 39 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_39_4 : checkRange 39 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_39_5 : checkRange 39 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_39_6 : checkRange 39 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_39_7 : checkRange 39 3935 558 = true := by decide +kernel

theorem pairs_39 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 39 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_39_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_39_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_39_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_39_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_39_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_39_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_39_6 d (by omega) (by omega)
  exact of_cert cert_39_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_40_0 : checkRange 40 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_40_1 : checkRange 40 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_40_2 : checkRange 40 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_40_3 : checkRange 40 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_40_4 : checkRange 40 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_40_5 : checkRange 40 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_40_6 : checkRange 40 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_40_7 : checkRange 40 3935 558 = true := by decide +kernel

theorem pairs_40 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 40 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_40_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_40_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_40_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_40_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_40_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_40_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_40_6 d (by omega) (by omega)
  exact of_cert cert_40_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_41_0 : checkRange 41 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_41_1 : checkRange 41 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_41_2 : checkRange 41 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_41_3 : checkRange 41 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_41_4 : checkRange 41 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_41_5 : checkRange 41 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_41_6 : checkRange 41 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_41_7 : checkRange 41 3935 558 = true := by decide +kernel

theorem pairs_41 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 41 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_41_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_41_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_41_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_41_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_41_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_41_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_41_6 d (by omega) (by omega)
  exact of_cert cert_41_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_42_0 : checkRange 42 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_42_1 : checkRange 42 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_42_2 : checkRange 42 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_42_3 : checkRange 42 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_42_4 : checkRange 42 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_42_5 : checkRange 42 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_42_6 : checkRange 42 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_42_7 : checkRange 42 3935 558 = true := by decide +kernel

theorem pairs_42 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 42 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_42_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_42_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_42_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_42_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_42_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_42_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_42_6 d (by omega) (by omega)
  exact of_cert cert_42_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_43_0 : checkRange 43 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_43_1 : checkRange 43 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_43_2 : checkRange 43 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_43_3 : checkRange 43 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_43_4 : checkRange 43 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_43_5 : checkRange 43 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_43_6 : checkRange 43 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_43_7 : checkRange 43 3935 558 = true := by decide +kernel

theorem pairs_43 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 43 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_43_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_43_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_43_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_43_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_43_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_43_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_43_6 d (by omega) (by omega)
  exact of_cert cert_43_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_44_0 : checkRange 44 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_44_1 : checkRange 44 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_44_2 : checkRange 44 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_44_3 : checkRange 44 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_44_4 : checkRange 44 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_44_5 : checkRange 44 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_44_6 : checkRange 44 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_44_7 : checkRange 44 3935 558 = true := by decide +kernel

theorem pairs_44 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 44 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_44_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_44_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_44_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_44_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_44_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_44_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_44_6 d (by omega) (by omega)
  exact of_cert cert_44_7 d (by omega) (by omega)

end Conjecture3.Regime2
