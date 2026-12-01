/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Regime2.Checker
import Regime2.Certs.M1
import Regime2.Certs.M2
import Regime2.Certs.M3
import Regime2.Certs.M4
import Regime2.Certs.M5
import Regime2.Certs.M6
import Regime2.Certs.M7
import Regime2.Certs.M8
import Regime2.Certs.M9
import Regime2.Certs.M10
import Regime2.Certs.M11
import Regime2.Certs.M12
import Regime2.Certs.M13
import Regime2.Certs.M14
import Regime2.Certs.M15
import Regime2.Certs.M16
import Regime2.Certs.M17
import Regime2.Certs.M18
import Regime2.Certs.M19
import Regime2.Certs.M20
import Regime2.Certs.M21
import Regime2.Certs.M22
import Regime2.Certs.M23
import Regime2.Certs.M24
import Regime2.Certs.M25
import Regime2.Certs.M26
import Regime2.Certs.M27
import Regime2.Certs.M28
import Regime2.Certs.M29
import Regime2.Certs.M30
import Regime2.Certs.M31
import Regime2.Certs.M32
import Regime2.Certs.M33
import Regime2.Certs.M34
import Regime2.Certs.M35
import Regime2.Certs.M36
import Regime2.Certs.M37
import Regime2.Certs.M38
import Regime2.Certs.M39
import Regime2.Certs.M40
import Regime2.Certs.M41
import Regime2.Certs.M42
import Regime2.Certs.M43
import Regime2.Certs.M44

/-!
# Regime 2: the narrow Hensel strip is empty

Proof outline (Ben's): with `d := r - p`, `r^2 ∣ L p` gives `m r^2 = (3d^2+2d) r - (d^3+d^2+12)`;
`1 ≤ m ≤ 44`; `s := 2 m r - (3d^2+2d)` satisfies `h_num1 : 3*d^2+2*d+s = 2*m*r` and
`s^2 = Delta m d`. For `d ≥ 4493` the Runge squeeze `delta9_not_sq_large` is contradictory;
for `d ≤ 4492` the kernel-checked certificates leave only `r ∈ {6, 49}`, both composite.
-/

namespace Conjecture3.Regime2

theorem pairs_1 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 1 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_1_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_1_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_1_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_1_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_1_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_1_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_1_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_1_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_1_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_1_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_1_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_1_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_1_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_1_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_1_14 d (by omega) (by omega)
  exact of_cert cert_1_15 d (by omega) (by omega)

theorem pairs_2 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 2 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_2_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_2_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_2_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_2_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_2_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_2_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_2_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_2_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_2_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_2_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_2_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_2_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_2_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_2_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_2_14 d (by omega) (by omega)
  exact of_cert cert_2_15 d (by omega) (by omega)

theorem pairs_3 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 3 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_3_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_3_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_3_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_3_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_3_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_3_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_3_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_3_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_3_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_3_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_3_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_3_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_3_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_3_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_3_14 d (by omega) (by omega)
  exact of_cert cert_3_15 d (by omega) (by omega)

theorem pairs_4 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 4 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_4_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_4_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_4_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_4_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_4_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_4_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_4_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_4_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_4_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_4_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_4_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_4_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_4_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_4_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_4_14 d (by omega) (by omega)
  exact of_cert cert_4_15 d (by omega) (by omega)

theorem pairs_5 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 5 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_5_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_5_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_5_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_5_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_5_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_5_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_5_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_5_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_5_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_5_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_5_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_5_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_5_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_5_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_5_14 d (by omega) (by omega)
  exact of_cert cert_5_15 d (by omega) (by omega)

theorem pairs_6 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 6 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_6_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_6_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_6_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_6_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_6_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_6_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_6_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_6_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_6_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_6_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_6_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_6_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_6_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_6_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_6_14 d (by omega) (by omega)
  exact of_cert cert_6_15 d (by omega) (by omega)

theorem pairs_7 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 7 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_7_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_7_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_7_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_7_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_7_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_7_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_7_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_7_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_7_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_7_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_7_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_7_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_7_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_7_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_7_14 d (by omega) (by omega)
  exact of_cert cert_7_15 d (by omega) (by omega)

theorem pairs_8 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 8 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_8_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_8_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_8_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_8_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_8_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_8_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_8_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_8_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_8_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_8_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_8_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_8_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_8_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_8_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_8_14 d (by omega) (by omega)
  exact of_cert cert_8_15 d (by omega) (by omega)

theorem pairs_9 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 9 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_9_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_9_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_9_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_9_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_9_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_9_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_9_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_9_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_9_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_9_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_9_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_9_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_9_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_9_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_9_14 d (by omega) (by omega)
  exact of_cert cert_9_15 d (by omega) (by omega)

theorem pairs_10 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 10 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_10_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_10_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_10_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_10_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_10_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_10_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_10_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_10_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_10_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_10_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_10_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_10_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_10_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_10_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_10_14 d (by omega) (by omega)
  exact of_cert cert_10_15 d (by omega) (by omega)

theorem pairs_11 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 11 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_11_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_11_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_11_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_11_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_11_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_11_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_11_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_11_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_11_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_11_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_11_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_11_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_11_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_11_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_11_14 d (by omega) (by omega)
  exact of_cert cert_11_15 d (by omega) (by omega)

theorem pairs_12 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 12 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_12_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_12_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_12_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_12_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_12_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_12_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_12_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_12_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_12_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_12_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_12_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_12_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_12_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_12_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_12_14 d (by omega) (by omega)
  exact of_cert cert_12_15 d (by omega) (by omega)

theorem pairs_13 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 13 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_13_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_13_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_13_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_13_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_13_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_13_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_13_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_13_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_13_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_13_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_13_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_13_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_13_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_13_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_13_14 d (by omega) (by omega)
  exact of_cert cert_13_15 d (by omega) (by omega)

theorem pairs_14 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 14 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_14_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_14_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_14_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_14_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_14_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_14_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_14_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_14_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_14_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_14_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_14_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_14_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_14_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_14_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_14_14 d (by omega) (by omega)
  exact of_cert cert_14_15 d (by omega) (by omega)

theorem pairs_15 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 15 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_15_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_15_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_15_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_15_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_15_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_15_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_15_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_15_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_15_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_15_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_15_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_15_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_15_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_15_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_15_14 d (by omega) (by omega)
  exact of_cert cert_15_15 d (by omega) (by omega)

theorem pairs_16 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 16 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_16_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_16_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_16_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_16_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_16_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_16_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_16_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_16_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_16_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_16_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_16_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_16_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_16_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_16_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_16_14 d (by omega) (by omega)
  exact of_cert cert_16_15 d (by omega) (by omega)

theorem pairs_17 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 17 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_17_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_17_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_17_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_17_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_17_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_17_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_17_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_17_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_17_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_17_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_17_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_17_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_17_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_17_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_17_14 d (by omega) (by omega)
  exact of_cert cert_17_15 d (by omega) (by omega)

theorem pairs_18 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 18 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_18_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_18_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_18_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_18_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_18_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_18_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_18_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_18_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_18_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_18_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_18_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_18_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_18_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_18_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_18_14 d (by omega) (by omega)
  exact of_cert cert_18_15 d (by omega) (by omega)

theorem pairs_19 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 19 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_19_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_19_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_19_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_19_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_19_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_19_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_19_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_19_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_19_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_19_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_19_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_19_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_19_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_19_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_19_14 d (by omega) (by omega)
  exact of_cert cert_19_15 d (by omega) (by omega)

theorem pairs_20 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 20 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_20_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_20_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_20_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_20_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_20_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_20_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_20_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_20_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_20_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_20_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_20_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_20_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_20_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_20_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_20_14 d (by omega) (by omega)
  exact of_cert cert_20_15 d (by omega) (by omega)

theorem pairs_21 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 21 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_21_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_21_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_21_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_21_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_21_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_21_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_21_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_21_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_21_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_21_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_21_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_21_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_21_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_21_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_21_14 d (by omega) (by omega)
  exact of_cert cert_21_15 d (by omega) (by omega)

theorem pairs_22 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 22 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_22_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_22_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_22_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_22_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_22_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_22_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_22_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_22_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_22_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_22_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_22_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_22_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_22_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_22_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_22_14 d (by omega) (by omega)
  exact of_cert cert_22_15 d (by omega) (by omega)

theorem pairs_23 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 23 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_23_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_23_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_23_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_23_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_23_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_23_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_23_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_23_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_23_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_23_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_23_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_23_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_23_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_23_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_23_14 d (by omega) (by omega)
  exact of_cert cert_23_15 d (by omega) (by omega)

theorem pairs_24 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 24 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_24_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_24_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_24_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_24_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_24_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_24_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_24_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_24_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_24_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_24_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_24_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_24_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_24_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_24_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_24_14 d (by omega) (by omega)
  exact of_cert cert_24_15 d (by omega) (by omega)

theorem pairs_25 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 25 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_25_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_25_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_25_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_25_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_25_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_25_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_25_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_25_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_25_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_25_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_25_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_25_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_25_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_25_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_25_14 d (by omega) (by omega)
  exact of_cert cert_25_15 d (by omega) (by omega)

theorem pairs_26 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 26 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_26_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_26_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_26_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_26_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_26_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_26_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_26_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_26_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_26_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_26_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_26_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_26_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_26_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_26_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_26_14 d (by omega) (by omega)
  exact of_cert cert_26_15 d (by omega) (by omega)

theorem pairs_27 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 27 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_27_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_27_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_27_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_27_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_27_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_27_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_27_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_27_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_27_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_27_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_27_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_27_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_27_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_27_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_27_14 d (by omega) (by omega)
  exact of_cert cert_27_15 d (by omega) (by omega)

theorem pairs_28 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 28 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_28_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_28_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_28_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_28_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_28_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_28_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_28_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_28_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_28_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_28_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_28_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_28_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_28_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_28_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_28_14 d (by omega) (by omega)
  exact of_cert cert_28_15 d (by omega) (by omega)

theorem pairs_29 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 29 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_29_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_29_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_29_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_29_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_29_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_29_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_29_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_29_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_29_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_29_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_29_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_29_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_29_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_29_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_29_14 d (by omega) (by omega)
  exact of_cert cert_29_15 d (by omega) (by omega)

theorem pairs_30 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 30 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_30_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_30_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_30_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_30_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_30_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_30_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_30_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_30_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_30_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_30_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_30_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_30_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_30_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_30_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_30_14 d (by omega) (by omega)
  exact of_cert cert_30_15 d (by omega) (by omega)

theorem pairs_31 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 31 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_31_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_31_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_31_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_31_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_31_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_31_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_31_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_31_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_31_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_31_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_31_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_31_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_31_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_31_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_31_14 d (by omega) (by omega)
  exact of_cert cert_31_15 d (by omega) (by omega)

theorem pairs_32 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 32 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_32_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_32_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_32_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_32_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_32_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_32_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_32_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_32_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_32_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_32_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_32_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_32_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_32_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_32_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_32_14 d (by omega) (by omega)
  exact of_cert cert_32_15 d (by omega) (by omega)

theorem pairs_33 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 33 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_33_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_33_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_33_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_33_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_33_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_33_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_33_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_33_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_33_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_33_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_33_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_33_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_33_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_33_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_33_14 d (by omega) (by omega)
  exact of_cert cert_33_15 d (by omega) (by omega)

theorem pairs_34 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 34 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_34_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_34_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_34_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_34_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_34_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_34_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_34_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_34_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_34_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_34_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_34_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_34_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_34_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_34_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_34_14 d (by omega) (by omega)
  exact of_cert cert_34_15 d (by omega) (by omega)

theorem pairs_35 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 35 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_35_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_35_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_35_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_35_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_35_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_35_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_35_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_35_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_35_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_35_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_35_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_35_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_35_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_35_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_35_14 d (by omega) (by omega)
  exact of_cert cert_35_15 d (by omega) (by omega)

theorem pairs_36 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 36 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_36_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_36_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_36_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_36_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_36_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_36_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_36_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_36_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_36_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_36_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_36_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_36_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_36_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_36_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_36_14 d (by omega) (by omega)
  exact of_cert cert_36_15 d (by omega) (by omega)

theorem pairs_37 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 37 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_37_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_37_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_37_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_37_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_37_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_37_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_37_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_37_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_37_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_37_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_37_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_37_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_37_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_37_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_37_14 d (by omega) (by omega)
  exact of_cert cert_37_15 d (by omega) (by omega)

theorem pairs_38 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 38 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_38_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_38_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_38_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_38_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_38_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_38_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_38_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_38_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_38_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_38_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_38_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_38_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_38_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_38_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_38_14 d (by omega) (by omega)
  exact of_cert cert_38_15 d (by omega) (by omega)

theorem pairs_39 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 39 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_39_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_39_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_39_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_39_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_39_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_39_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_39_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_39_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_39_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_39_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_39_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_39_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_39_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_39_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_39_14 d (by omega) (by omega)
  exact of_cert cert_39_15 d (by omega) (by omega)

theorem pairs_40 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 40 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_40_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_40_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_40_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_40_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_40_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_40_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_40_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_40_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_40_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_40_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_40_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_40_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_40_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_40_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_40_14 d (by omega) (by omega)
  exact of_cert cert_40_15 d (by omega) (by omega)

theorem pairs_41 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 41 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_41_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_41_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_41_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_41_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_41_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_41_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_41_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_41_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_41_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_41_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_41_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_41_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_41_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_41_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_41_14 d (by omega) (by omega)
  exact of_cert cert_41_15 d (by omega) (by omega)

theorem pairs_42 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 42 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_42_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_42_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_42_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_42_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_42_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_42_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_42_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_42_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_42_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_42_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_42_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_42_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_42_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_42_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_42_14 d (by omega) (by omega)
  exact of_cert cert_42_15 d (by omega) (by omega)

theorem pairs_43 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 43 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_43_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_43_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_43_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_43_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_43_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_43_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_43_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_43_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_43_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_43_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_43_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_43_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_43_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_43_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_43_14 d (by omega) (by omega)
  exact of_cert cert_43_15 d (by omega) (by omega)

theorem pairs_44 (d : ℤ) (h1 : 1 ≤ d) (h2 : d ≤ 4492) : checkPair 44 d = true := by
  rcases lt_or_ge d 282 with h | h
  · exact of_cert cert_44_0 d (by omega) (by omega)
  rcases lt_or_ge d 563 with h | h
  · exact of_cert cert_44_1 d (by omega) (by omega)
  rcases lt_or_ge d 844 with h | h
  · exact of_cert cert_44_2 d (by omega) (by omega)
  rcases lt_or_ge d 1125 with h | h
  · exact of_cert cert_44_3 d (by omega) (by omega)
  rcases lt_or_ge d 1406 with h | h
  · exact of_cert cert_44_4 d (by omega) (by omega)
  rcases lt_or_ge d 1687 with h | h
  · exact of_cert cert_44_5 d (by omega) (by omega)
  rcases lt_or_ge d 1968 with h | h
  · exact of_cert cert_44_6 d (by omega) (by omega)
  rcases lt_or_ge d 2249 with h | h
  · exact of_cert cert_44_7 d (by omega) (by omega)
  rcases lt_or_ge d 2530 with h | h
  · exact of_cert cert_44_8 d (by omega) (by omega)
  rcases lt_or_ge d 2811 with h | h
  · exact of_cert cert_44_9 d (by omega) (by omega)
  rcases lt_or_ge d 3092 with h | h
  · exact of_cert cert_44_10 d (by omega) (by omega)
  rcases lt_or_ge d 3373 with h | h
  · exact of_cert cert_44_11 d (by omega) (by omega)
  rcases lt_or_ge d 3654 with h | h
  · exact of_cert cert_44_12 d (by omega) (by omega)
  rcases lt_or_ge d 3935 with h | h
  · exact of_cert cert_44_13 d (by omega) (by omega)
  rcases lt_or_ge d 4216 with h | h
  · exact of_cert cert_44_14 d (by omega) (by omega)
  exact of_cert cert_44_15 d (by omega) (by omega)

theorem allPairs (m d : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 44) (h1 : 1 ≤ d) (h2 : d ≤ 4492) :
    checkPair m d = true := by
  interval_cases m
  exacts [pairs_1 d h1 h2, pairs_2 d h1 h2, pairs_3 d h1 h2, pairs_4 d h1 h2, pairs_5 d h1 h2, pairs_6 d h1 h2, pairs_7 d h1 h2, pairs_8 d h1 h2, pairs_9 d h1 h2, pairs_10 d h1 h2, pairs_11 d h1 h2, pairs_12 d h1 h2, pairs_13 d h1 h2, pairs_14 d h1 h2, pairs_15 d h1 h2, pairs_16 d h1 h2, pairs_17 d h1 h2, pairs_18 d h1 h2, pairs_19 d h1 h2, pairs_20 d h1 h2, pairs_21 d h1 h2, pairs_22 d h1 h2, pairs_23 d h1 h2, pairs_24 d h1 h2, pairs_25 d h1 h2, pairs_26 d h1 h2, pairs_27 d h1 h2, pairs_28 d h1 h2, pairs_29 d h1 h2, pairs_30 d h1 h2, pairs_31 d h1 h2, pairs_32 d h1 h2, pairs_33 d h1 h2, pairs_34 d h1 h2, pairs_35 d h1 h2, pairs_36 d h1 h2, pairs_37 d h1 h2, pairs_38 d h1 h2, pairs_39 d h1 h2, pairs_40 d h1 h2, pairs_41 d h1 h2, pairs_42 d h1 h2, pairs_43 d h1 h2, pairs_44 d h1 h2]

/-- Step 3: Complete Unconditional Closure of Regime 2. (Statement verbatim from Ben.) -/
theorem regime2_narrow_hensel_strip_empty (p r : ℤ)
    (hp : Nat.Prime p.toNat) (hr : Nat.Prime r.toNat)
    (h_lower : p < r) (h_strip : (r - p) ^ 2 < 15 * p)
    (h_div : r ^ 2 ∣ L p) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, p = r - d := ⟨r - p, by ring⟩
  have hsd : r - (r - d) = d := by ring
  rw [hsd] at h_strip
  have hp2 : 2 ≤ r - d := by
    have := hp.two_le
    omega
  have hd1 : 1 ≤ d := by omega
  have hr_pos : 0 < r := by omega
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hd3 : 1 ≤ d ^ 3 := by nlinarith
  obtain ⟨k, hk⟩ := h_div
  have hL : L (r - d) = r ^ 3 - (3 * d + 1) * r ^ 2 + (3 * d ^ 2 + 2 * d) * r
      - (d ^ 3 + d ^ 2 + 12) := by
    unfold L
    ring
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = k - r + 3 * d + 1 := ⟨_, rfl⟩
  have hmr : m * r ^ 2 = (3 * d ^ 2 + 2 * d) * r - (d ^ 3 + d ^ 2 + 12) := by
    rw [hm_def]
    linear_combination hL - hk
  -- m bounds
  have hA0 : 0 ≤ 3 * d ^ 2 + 2 * d := by nlinarith
  have hm1 : 1 ≤ m := by
    have hrd : d + 2 ≤ r := by omega
    have h2 : (3 * d ^ 2 + 2 * d) * (d + 2) ≤ (3 * d ^ 2 + 2 * d) * r :=
      mul_le_mul_of_nonneg_left hrd hA0
    by_contra h
    push_neg at h
    have h1 : m * r ^ 2 ≤ 0 * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by omega) (sq_nonneg r)
    nlinarith
  have hm44 : m ≤ 44 := by
    by_contra h
    push_neg at h
    have h1 : 45 * r ^ 2 ≤ m * r ^ 2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg r)
    have hA : 3 * d ^ 2 + 2 * d < 45 * r := by nlinarith
    have h2 : (3 * d ^ 2 + 2 * d) * r < 45 * r * r := mul_lt_mul_of_pos_right hA hr_pos
    nlinarith
  -- s and Ben's identity h_num1
  obtain ⟨s, hs_def⟩ : ∃ s : ℤ, s = 2 * m * r - (3 * d ^ 2 + 2 * d) := ⟨_, rfl⟩
  have h_num1 : 3 * d ^ 2 + 2 * d + s = 2 * m * r := by
    rw [hs_def]
    ring
  have hs_sq : s ^ 2 = Delta m d := by
    unfold Delta
    rw [hs_def]
    linear_combination (4 * m) * hmr
  rcases le_or_gt 4493 d with hbig | hsmall
  · -- Runge squeeze
    obtain ⟨h1, h2, h3⟩ := delta9_not_sq_large m d hm1 (by omega) hbig
    have hD : Delta9 m d = (3 * |s|) ^ 2 := by
      unfold Delta9
      rw [mul_pow, sq_abs, ← hs_sq]
      ring
    exact squeeze (Q m d) (3 * |s|) (Delta9 m d) (by positivity) (Q_nonneg m d hm1 hm44 hbig)
      h1 h2 hD h3
  · -- finite range: kernel certificates
    have hc := allPairs m d hm1 hm44 hd1 (by omega)
    rcases checkPair_sound m d s r hm1 hs_sq h_num1 hc (by omega) h_strip with h6 | h49
    · subst h6
      first
      | exact absurd hr (by norm_num)
      | exact absurd hr (by decide)
      | (rw [show Int.toNat 6 = 6 from rfl] at hr; norm_num at hr)
    · subst h49
      first
      | exact absurd hr (by norm_num)
      | exact absurd hr (by decide)
      | (rw [show Int.toNat 49 = 49 from rfl] at hr; norm_num at hr)

end Conjecture3.Regime2
