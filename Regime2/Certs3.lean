/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.Checker

/-! # Finite certificates, m = 23..33 (kernel evaluation via `decide +kernel`) -/

namespace Conjecture3.Regime2

set_option maxHeartbeats 4000000 in
theorem cert_23_0 : checkRange 23 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_23_1 : checkRange 23 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_23_2 : checkRange 23 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_23_3 : checkRange 23 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_23_4 : checkRange 23 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_23_5 : checkRange 23 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_23_6 : checkRange 23 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_23_7 : checkRange 23 3935 558 = true := by decide +kernel

theorem pairs_23 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 23 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_23_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_23_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_23_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_23_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_23_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_23_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_23_6 d (by omega) (by omega)
  exact of_cert cert_23_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_24_0 : checkRange 24 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_24_1 : checkRange 24 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_24_2 : checkRange 24 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_24_3 : checkRange 24 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_24_4 : checkRange 24 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_24_5 : checkRange 24 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_24_6 : checkRange 24 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_24_7 : checkRange 24 3935 558 = true := by decide +kernel

theorem pairs_24 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 24 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_24_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_24_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_24_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_24_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_24_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_24_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_24_6 d (by omega) (by omega)
  exact of_cert cert_24_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_25_0 : checkRange 25 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_25_1 : checkRange 25 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_25_2 : checkRange 25 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_25_3 : checkRange 25 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_25_4 : checkRange 25 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_25_5 : checkRange 25 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_25_6 : checkRange 25 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_25_7 : checkRange 25 3935 558 = true := by decide +kernel

theorem pairs_25 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 25 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_25_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_25_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_25_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_25_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_25_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_25_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_25_6 d (by omega) (by omega)
  exact of_cert cert_25_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_26_0 : checkRange 26 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_26_1 : checkRange 26 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_26_2 : checkRange 26 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_26_3 : checkRange 26 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_26_4 : checkRange 26 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_26_5 : checkRange 26 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_26_6 : checkRange 26 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_26_7 : checkRange 26 3935 558 = true := by decide +kernel

theorem pairs_26 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 26 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_26_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_26_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_26_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_26_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_26_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_26_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_26_6 d (by omega) (by omega)
  exact of_cert cert_26_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_27_0 : checkRange 27 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_27_1 : checkRange 27 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_27_2 : checkRange 27 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_27_3 : checkRange 27 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_27_4 : checkRange 27 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_27_5 : checkRange 27 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_27_6 : checkRange 27 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_27_7 : checkRange 27 3935 558 = true := by decide +kernel

theorem pairs_27 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 27 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_27_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_27_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_27_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_27_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_27_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_27_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_27_6 d (by omega) (by omega)
  exact of_cert cert_27_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_28_0 : checkRange 28 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_28_1 : checkRange 28 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_28_2 : checkRange 28 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_28_3 : checkRange 28 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_28_4 : checkRange 28 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_28_5 : checkRange 28 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_28_6 : checkRange 28 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_28_7 : checkRange 28 3935 558 = true := by decide +kernel

theorem pairs_28 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 28 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_28_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_28_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_28_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_28_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_28_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_28_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_28_6 d (by omega) (by omega)
  exact of_cert cert_28_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_29_0 : checkRange 29 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_29_1 : checkRange 29 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_29_2 : checkRange 29 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_29_3 : checkRange 29 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_29_4 : checkRange 29 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_29_5 : checkRange 29 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_29_6 : checkRange 29 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_29_7 : checkRange 29 3935 558 = true := by decide +kernel

theorem pairs_29 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 29 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_29_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_29_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_29_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_29_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_29_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_29_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_29_6 d (by omega) (by omega)
  exact of_cert cert_29_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_30_0 : checkRange 30 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_30_1 : checkRange 30 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_30_2 : checkRange 30 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_30_3 : checkRange 30 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_30_4 : checkRange 30 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_30_5 : checkRange 30 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_30_6 : checkRange 30 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_30_7 : checkRange 30 3935 558 = true := by decide +kernel

theorem pairs_30 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 30 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_30_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_30_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_30_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_30_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_30_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_30_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_30_6 d (by omega) (by omega)
  exact of_cert cert_30_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_31_0 : checkRange 31 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_31_1 : checkRange 31 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_31_2 : checkRange 31 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_31_3 : checkRange 31 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_31_4 : checkRange 31 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_31_5 : checkRange 31 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_31_6 : checkRange 31 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_31_7 : checkRange 31 3935 558 = true := by decide +kernel

theorem pairs_31 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 31 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_31_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_31_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_31_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_31_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_31_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_31_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_31_6 d (by omega) (by omega)
  exact of_cert cert_31_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_32_0 : checkRange 32 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_32_1 : checkRange 32 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_32_2 : checkRange 32 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_32_3 : checkRange 32 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_32_4 : checkRange 32 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_32_5 : checkRange 32 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_32_6 : checkRange 32 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_32_7 : checkRange 32 3935 558 = true := by decide +kernel

theorem pairs_32 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 32 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_32_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_32_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_32_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_32_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_32_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_32_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_32_6 d (by omega) (by omega)
  exact of_cert cert_32_7 d (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem cert_33_0 : checkRange 33 1 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_33_1 : checkRange 33 563 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_33_2 : checkRange 33 1125 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_33_3 : checkRange 33 1687 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_33_4 : checkRange 33 2249 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_33_5 : checkRange 33 2811 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_33_6 : checkRange 33 3373 562 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem cert_33_7 : checkRange 33 3935 558 = true := by decide +kernel

theorem pairs_33 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 33 d = true := by
  rcases lt_or_le d 563 with h | h
  · exact of_cert cert_33_0 d (by omega) (by omega)
  rcases lt_or_le d 1125 with h | h
  · exact of_cert cert_33_1 d (by omega) (by omega)
  rcases lt_or_le d 1687 with h | h
  · exact of_cert cert_33_2 d (by omega) (by omega)
  rcases lt_or_le d 2249 with h | h
  · exact of_cert cert_33_3 d (by omega) (by omega)
  rcases lt_or_le d 2811 with h | h
  · exact of_cert cert_33_4 d (by omega) (by omega)
  rcases lt_or_le d 3373 with h | h
  · exact of_cert cert_33_5 d (by omega) (by omega)
  rcases lt_or_le d 3935 with h | h
  · exact of_cert cert_33_6 d (by omega) (by omega)
  exact of_cert cert_33_7 d (by omega) (by omega)

end Conjecture3.Regime2
