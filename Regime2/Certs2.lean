/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.Checker

/-! # Finite certificates, m = 12..22 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

set_option maxHeartbeats 4000000 in
theorem cert_12_0 : checkRange 12 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_12_1 : checkRange 12 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_12_2 : checkRange 12 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_12_3 : checkRange 12 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_12_4 : checkRange 12 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_12_5 : checkRange 12 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_12_6 : checkRange 12 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_12_7 : checkRange 12 3935 558 = true := by decide +kernel

theorem pairs_12 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 12 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_12_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_12_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_12_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_12_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_12_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_12_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_12_6 d (by omega) (by omega)
  exact of_cert cert_12_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_13_0 : checkRange 13 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_13_1 : checkRange 13 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_13_2 : checkRange 13 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_13_3 : checkRange 13 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_13_4 : checkRange 13 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_13_5 : checkRange 13 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_13_6 : checkRange 13 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_13_7 : checkRange 13 3935 558 = true := by decide +kernel

theorem pairs_13 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 13 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_13_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_13_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_13_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_13_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_13_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_13_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_13_6 d (by omega) (by omega)
  exact of_cert cert_13_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_14_0 : checkRange 14 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_14_1 : checkRange 14 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_14_2 : checkRange 14 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_14_3 : checkRange 14 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_14_4 : checkRange 14 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_14_5 : checkRange 14 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_14_6 : checkRange 14 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_14_7 : checkRange 14 3935 558 = true := by decide +kernel

theorem pairs_14 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 14 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_14_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_14_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_14_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_14_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_14_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_14_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_14_6 d (by omega) (by omega)
  exact of_cert cert_14_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_15_0 : checkRange 15 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_15_1 : checkRange 15 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_15_2 : checkRange 15 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_15_3 : checkRange 15 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_15_4 : checkRange 15 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_15_5 : checkRange 15 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_15_6 : checkRange 15 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_15_7 : checkRange 15 3935 558 = true := by decide +kernel

theorem pairs_15 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 15 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_15_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_15_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_15_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_15_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_15_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_15_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_15_6 d (by omega) (by omega)
  exact of_cert cert_15_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_16_0 : checkRange 16 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_16_1 : checkRange 16 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_16_2 : checkRange 16 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_16_3 : checkRange 16 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_16_4 : checkRange 16 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_16_5 : checkRange 16 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_16_6 : checkRange 16 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_16_7 : checkRange 16 3935 558 = true := by decide +kernel

theorem pairs_16 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 16 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_16_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_16_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_16_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_16_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_16_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_16_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_16_6 d (by omega) (by omega)
  exact of_cert cert_16_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_17_0 : checkRange 17 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_17_1 : checkRange 17 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_17_2 : checkRange 17 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_17_3 : checkRange 17 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_17_4 : checkRange 17 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_17_5 : checkRange 17 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_17_6 : checkRange 17 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_17_7 : checkRange 17 3935 558 = true := by decide +kernel

theorem pairs_17 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 17 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_17_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_17_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_17_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_17_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_17_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_17_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_17_6 d (by omega) (by omega)
  exact of_cert cert_17_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_18_0 : checkRange 18 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_18_1 : checkRange 18 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_18_2 : checkRange 18 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_18_3 : checkRange 18 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_18_4 : checkRange 18 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_18_5 : checkRange 18 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_18_6 : checkRange 18 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_18_7 : checkRange 18 3935 558 = true := by decide +kernel

theorem pairs_18 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 18 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_18_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_18_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_18_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_18_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_18_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_18_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_18_6 d (by omega) (by omega)
  exact of_cert cert_18_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_19_0 : checkRange 19 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_19_1 : checkRange 19 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_19_2 : checkRange 19 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_19_3 : checkRange 19 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_19_4 : checkRange 19 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_19_5 : checkRange 19 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_19_6 : checkRange 19 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_19_7 : checkRange 19 3935 558 = true := by decide +kernel

theorem pairs_19 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 19 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_19_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_19_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_19_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_19_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_19_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_19_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_19_6 d (by omega) (by omega)
  exact of_cert cert_19_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_20_0 : checkRange 20 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_20_1 : checkRange 20 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_20_2 : checkRange 20 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_20_3 : checkRange 20 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_20_4 : checkRange 20 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_20_5 : checkRange 20 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_20_6 : checkRange 20 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_20_7 : checkRange 20 3935 558 = true := by decide +kernel

theorem pairs_20 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 20 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_20_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_20_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_20_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_20_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_20_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_20_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_20_6 d (by omega) (by omega)
  exact of_cert cert_20_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_21_0 : checkRange 21 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_21_1 : checkRange 21 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_21_2 : checkRange 21 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_21_3 : checkRange 21 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_21_4 : checkRange 21 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_21_5 : checkRange 21 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_21_6 : checkRange 21 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_21_7 : checkRange 21 3935 558 = true := by decide +kernel

theorem pairs_21 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 21 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_21_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_21_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_21_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_21_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_21_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_21_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_21_6 d (by omega) (by omega)
  exact of_cert cert_21_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_22_0 : checkRange 22 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_22_1 : checkRange 22 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_22_2 : checkRange 22 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_22_3 : checkRange 22 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_22_4 : checkRange 22 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_22_5 : checkRange 22 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_22_6 : checkRange 22 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_22_7 : checkRange 22 3935 558 = true := by decide +kernel

theorem pairs_22 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 22 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_22_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_22_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_22_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_22_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_22_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_22_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_22_6 d (by omega) (by omega)
  exact of_cert cert_22_7 d (by omega) (by omega)

end Conjecture3.Regime2
