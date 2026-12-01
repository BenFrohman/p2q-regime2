/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.Checker

/-! # Finite certificates, m = 1..11 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

set_option maxHeartbeats 4000000 in
theorem cert_1_0 : checkRange 1 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_1_1 : checkRange 1 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_1_2 : checkRange 1 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_1_3 : checkRange 1 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_1_4 : checkRange 1 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_1_5 : checkRange 1 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_1_6 : checkRange 1 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_1_7 : checkRange 1 3935 558 = true := by decide +kernel

theorem pairs_1 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 1 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_1_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_1_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_1_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_1_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_1_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_1_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_1_6 d (by omega) (by omega)
  exact of_cert cert_1_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_2_0 : checkRange 2 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_2_1 : checkRange 2 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_2_2 : checkRange 2 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_2_3 : checkRange 2 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_2_4 : checkRange 2 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_2_5 : checkRange 2 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_2_6 : checkRange 2 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_2_7 : checkRange 2 3935 558 = true := by decide +kernel

theorem pairs_2 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 2 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_2_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_2_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_2_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_2_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_2_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_2_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_2_6 d (by omega) (by omega)
  exact of_cert cert_2_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_3_0 : checkRange 3 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_3_1 : checkRange 3 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_3_2 : checkRange 3 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_3_3 : checkRange 3 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_3_4 : checkRange 3 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_3_5 : checkRange 3 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_3_6 : checkRange 3 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_3_7 : checkRange 3 3935 558 = true := by decide +kernel

theorem pairs_3 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 3 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_3_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_3_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_3_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_3_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_3_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_3_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_3_6 d (by omega) (by omega)
  exact of_cert cert_3_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_4_0 : checkRange 4 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_4_1 : checkRange 4 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_4_2 : checkRange 4 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_4_3 : checkRange 4 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_4_4 : checkRange 4 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_4_5 : checkRange 4 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_4_6 : checkRange 4 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_4_7 : checkRange 4 3935 558 = true := by decide +kernel

theorem pairs_4 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 4 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_4_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_4_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_4_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_4_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_4_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_4_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_4_6 d (by omega) (by omega)
  exact of_cert cert_4_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_5_0 : checkRange 5 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_5_1 : checkRange 5 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_5_2 : checkRange 5 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_5_3 : checkRange 5 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_5_4 : checkRange 5 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_5_5 : checkRange 5 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_5_6 : checkRange 5 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_5_7 : checkRange 5 3935 558 = true := by decide +kernel

theorem pairs_5 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 5 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_5_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_5_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_5_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_5_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_5_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_5_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_5_6 d (by omega) (by omega)
  exact of_cert cert_5_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_6_0 : checkRange 6 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_6_1 : checkRange 6 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_6_2 : checkRange 6 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_6_3 : checkRange 6 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_6_4 : checkRange 6 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_6_5 : checkRange 6 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_6_6 : checkRange 6 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_6_7 : checkRange 6 3935 558 = true := by decide +kernel

theorem pairs_6 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 6 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_6_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_6_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_6_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_6_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_6_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_6_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_6_6 d (by omega) (by omega)
  exact of_cert cert_6_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_7_0 : checkRange 7 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_7_1 : checkRange 7 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_7_2 : checkRange 7 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_7_3 : checkRange 7 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_7_4 : checkRange 7 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_7_5 : checkRange 7 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_7_6 : checkRange 7 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_7_7 : checkRange 7 3935 558 = true := by decide +kernel

theorem pairs_7 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 7 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_7_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_7_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_7_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_7_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_7_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_7_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_7_6 d (by omega) (by omega)
  exact of_cert cert_7_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_8_0 : checkRange 8 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_8_1 : checkRange 8 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_8_2 : checkRange 8 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_8_3 : checkRange 8 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_8_4 : checkRange 8 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_8_5 : checkRange 8 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_8_6 : checkRange 8 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_8_7 : checkRange 8 3935 558 = true := by decide +kernel

theorem pairs_8 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 8 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_8_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_8_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_8_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_8_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_8_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_8_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_8_6 d (by omega) (by omega)
  exact of_cert cert_8_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_9_0 : checkRange 9 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_9_1 : checkRange 9 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_9_2 : checkRange 9 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_9_3 : checkRange 9 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_9_4 : checkRange 9 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_9_5 : checkRange 9 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_9_6 : checkRange 9 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_9_7 : checkRange 9 3935 558 = true := by decide +kernel

theorem pairs_9 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 9 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_9_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_9_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_9_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_9_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_9_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_9_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_9_6 d (by omega) (by omega)
  exact of_cert cert_9_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_10_0 : checkRange 10 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_10_1 : checkRange 10 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_10_2 : checkRange 10 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_10_3 : checkRange 10 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_10_4 : checkRange 10 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_10_5 : checkRange 10 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_10_6 : checkRange 10 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_10_7 : checkRange 10 3935 558 = true := by decide +kernel

theorem pairs_10 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 10 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_10_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_10_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_10_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_10_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_10_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_10_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_10_6 d (by omega) (by omega)
  exact of_cert cert_10_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_11_0 : checkRange 11 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_11_1 : checkRange 11 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_11_2 : checkRange 11 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_11_3 : checkRange 11 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_11_4 : checkRange 11 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_11_5 : checkRange 11 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_11_6 : checkRange 11 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_11_7 : checkRange 11 3935 558 = true := by decide +kernel

theorem pairs_11 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 11 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_11_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_11_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_11_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_11_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_11_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_11_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_11_6 d (by omega) (by omega)
  exact of_cert cert_11_7 d (by omega) (by omega)

end Conjecture3.Regime2
