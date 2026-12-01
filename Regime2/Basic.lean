/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib.Tactic

/-!
# Conjecture3.Regime2: definitions and the Runge squeeze for `d ≥ 4493`

`L`, `Q`, `Delta`, `Delta9` are Ben's definitions, verbatim, in Ben's namespace.
For each `1 ≤ m ≤ 45`, `Q m d` is rewritten to a closed quadratic (the integer division by 18 is
evaluated once by `decide`), and the three Runge facts are proved by linear arithmetic over
polynomial monomials, with the hint `(d - 4493)^2 ≥ 0`, `d - 4493 ≥ 0`.
-/

namespace Conjecture3.Regime2

def L (p : ℤ) : ℤ := p ^ 3 - p ^ 2 - 12

def Q (m d : ℤ) : ℤ :=
  9 * d ^ 2 + (6 - 2 * m) * d + ((36 - 36 * m) - (6 - 2 * m) ^ 2) / 18

def Delta (m d : ℤ) : ℤ :=
  (3 * d ^ 2 + 2 * d) ^ 2 - 4 * m * (d ^ 3 + d ^ 2 + 12)

def Delta9 (m d : ℤ) : ℤ := 9 * Delta m d

theorem Q_1 (d : ℤ) : Q 1 d = 9 * d ^ 2 + (4) * d + (-1) := by
  have hc : ((36 - 36 * (1 : ℤ)) - (6 - 2 * (1 : ℤ)) ^ 2) / 18 = -1 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_1 (d : ℤ) (hd : 4493 ≤ d) : (Q 1 d - 1) ^ 2 < Delta9 1 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_1]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_1 (d : ℤ) (hd : 4493 ≤ d) : Delta9 1 d < (Q 1 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_1]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_1 (d : ℤ) (hd : 4493 ≤ d) : Delta9 1 d ≠ Q 1 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_1]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (8)*d + (-433) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_2 (d : ℤ) : Q 2 d = 9 * d ^ 2 + (2) * d + (-3) := by
  have hc : ((36 - 36 * (2 : ℤ)) - (6 - 2 * (2 : ℤ)) ^ 2) / 18 = -3 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_2 (d : ℤ) (hd : 4493 ≤ d) : (Q 2 d - 1) ^ 2 < Delta9 2 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_2]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_2 (d : ℤ) (hd : 4493 ≤ d) : Delta9 2 d < (Q 2 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_2]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_2 (d : ℤ) (hd : 4493 ≤ d) : Delta9 2 d ≠ Q 2 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_2]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (12)*d + (-873) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_3 (d : ℤ) : Q 3 d = 9 * d ^ 2 + (0) * d + (-4) := by
  have hc : ((36 - 36 * (3 : ℤ)) - (6 - 2 * (3 : ℤ)) ^ 2) / 18 = -4 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_3 (d : ℤ) (hd : 4493 ≤ d) : (Q 3 d - 1) ^ 2 < Delta9 3 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_3]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_3 (d : ℤ) (hd : 4493 ≤ d) : Delta9 3 d < (Q 3 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_3]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_3 (d : ℤ) (hd : 4493 ≤ d) : Delta9 3 d ≠ Q 3 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_3]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 0*d + (-1312) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_4 (d : ℤ) : Q 4 d = 9 * d ^ 2 + (-2) * d + (-7) := by
  have hc : ((36 - 36 * (4 : ℤ)) - (6 - 2 * (4 : ℤ)) ^ 2) / 18 = -7 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_4 (d : ℤ) (hd : 4493 ≤ d) : (Q 4 d - 1) ^ 2 < Delta9 4 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_4]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_4 (d : ℤ) (hd : 4493 ≤ d) : Delta9 4 d < (Q 4 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_4]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_4 (d : ℤ) (hd : 4493 ≤ d) : Delta9 4 d ≠ Q 4 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_4]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (-28)*d + (-1777) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_5 (d : ℤ) : Q 5 d = 9 * d ^ 2 + (-4) * d + (-9) := by
  have hc : ((36 - 36 * (5 : ℤ)) - (6 - 2 * (5 : ℤ)) ^ 2) / 18 = -9 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_5 (d : ℤ) (hd : 4493 ≤ d) : (Q 5 d - 1) ^ 2 < Delta9 5 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_5]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_5 (d : ℤ) (hd : 4493 ≤ d) : Delta9 5 d < (Q 5 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_5]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_5 (d : ℤ) (hd : 4493 ≤ d) : Delta9 5 d ≠ Q 5 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_5]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (-72)*d + (-2241) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_6 (d : ℤ) : Q 6 d = 9 * d ^ 2 + (-6) * d + (-12) := by
  have hc : ((36 - 36 * (6 : ℤ)) - (6 - 2 * (6 : ℤ)) ^ 2) / 18 = -12 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_6 (d : ℤ) (hd : 4493 ≤ d) : (Q 6 d - 1) ^ 2 < Delta9 6 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_6]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_6 (d : ℤ) (hd : 4493 ≤ d) : Delta9 6 d < (Q 6 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_6]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_6 (d : ℤ) (hd : 4493 ≤ d) : Delta9 6 d ≠ Q 6 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_6]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -144*d + (-2736) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_7 (d : ℤ) : Q 7 d = 9 * d ^ 2 + (-8) * d + (-16) := by
  have hc : ((36 - 36 * (7 : ℤ)) - (6 - 2 * (7 : ℤ)) ^ 2) / 18 = -16 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_7 (d : ℤ) (hd : 4493 ≤ d) : (Q 7 d - 1) ^ 2 < Delta9 7 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_7]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_7 (d : ℤ) (hd : 4493 ≤ d) : Delta9 7 d < (Q 7 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_7]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_7 (d : ℤ) (hd : 4493 ≤ d) : Delta9 7 d ≠ Q 7 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_7]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-256)*d + (-3280) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_8 (d : ℤ) : Q 8 d = 9 * d ^ 2 + (-10) * d + (-20) := by
  have hc : ((36 - 36 * (8 : ℤ)) - (6 - 2 * (8 : ℤ)) ^ 2) / 18 = -20 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_8 (d : ℤ) (hd : 4493 ≤ d) : (Q 8 d - 1) ^ 2 < Delta9 8 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_8]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_8 (d : ℤ) (hd : 4493 ≤ d) : Delta9 8 d < (Q 8 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_8]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_8 (d : ℤ) (hd : 4493 ≤ d) : Delta9 8 d ≠ Q 8 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_8]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-400)*d + (-3856) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_9 (d : ℤ) : Q 9 d = 9 * d ^ 2 + (-12) * d + (-24) := by
  have hc : ((36 - 36 * (9 : ℤ)) - (6 - 2 * (9 : ℤ)) ^ 2) / 18 = -24 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_9 (d : ℤ) (hd : 4493 ≤ d) : (Q 9 d - 1) ^ 2 < Delta9 9 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_9]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_9 (d : ℤ) (hd : 4493 ≤ d) : Delta9 9 d < (Q 9 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_9]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_9 (d : ℤ) (hd : 4493 ≤ d) : Delta9 9 d ≠ Q 9 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_9]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -576*d + (-4464) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_10 (d : ℤ) : Q 10 d = 9 * d ^ 2 + (-14) * d + (-29) := by
  have hc : ((36 - 36 * (10 : ℤ)) - (6 - 2 * (10 : ℤ)) ^ 2) / 18 = -29 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_10 (d : ℤ) (hd : 4493 ≤ d) : (Q 10 d - 1) ^ 2 < Delta9 10 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_10]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_10 (d : ℤ) (hd : 4493 ≤ d) : Delta9 10 d < (Q 10 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_10]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_10 (d : ℤ) (hd : 4493 ≤ d) : Delta9 10 d ≠ Q 10 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_10]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (-812)*d + (-5161) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_11 (d : ℤ) : Q 11 d = 9 * d ^ 2 + (-16) * d + (-35) := by
  have hc : ((36 - 36 * (11 : ℤ)) - (6 - 2 * (11 : ℤ)) ^ 2) / 18 = -35 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_11 (d : ℤ) (hd : 4493 ≤ d) : (Q 11 d - 1) ^ 2 < Delta9 11 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_11]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_11 (d : ℤ) (hd : 4493 ≤ d) : Delta9 11 d < (Q 11 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_11]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_11 (d : ℤ) (hd : 4493 ≤ d) : Delta9 11 d ≠ Q 11 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_11]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (-1120)*d + (-5977) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_12 (d : ℤ) : Q 12 d = 9 * d ^ 2 + (-18) * d + (-40) := by
  have hc : ((36 - 36 * (12 : ℤ)) - (6 - 2 * (12 : ℤ)) ^ 2) / 18 = -40 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_12 (d : ℤ) (hd : 4493 ≤ d) : (Q 12 d - 1) ^ 2 < Delta9 12 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_12]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_12 (d : ℤ) (hd : 4493 ≤ d) : Delta9 12 d < (Q 12 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_12]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_12 (d : ℤ) (hd : 4493 ≤ d) : Delta9 12 d ≠ Q 12 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_12]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -1440*d + (-6784) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_13 (d : ℤ) : Q 13 d = 9 * d ^ 2 + (-20) * d + (-47) := by
  have hc : ((36 - 36 * (13 : ℤ)) - (6 - 2 * (13 : ℤ)) ^ 2) / 18 = -47 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_13 (d : ℤ) (hd : 4493 ≤ d) : (Q 13 d - 1) ^ 2 < Delta9 13 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_13]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_13 (d : ℤ) (hd : 4493 ≤ d) : Delta9 13 d < (Q 13 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_13]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_13 (d : ℤ) (hd : 4493 ≤ d) : Delta9 13 d ≠ Q 13 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_13]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (-1880)*d + (-7825) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_14 (d : ℤ) : Q 14 d = 9 * d ^ 2 + (-22) * d + (-53) := by
  have hc : ((36 - 36 * (14 : ℤ)) - (6 - 2 * (14 : ℤ)) ^ 2) / 18 = -53 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_14 (d : ℤ) (hd : 4493 ≤ d) : (Q 14 d - 1) ^ 2 < Delta9 14 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_14]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_14 (d : ℤ) (hd : 4493 ≤ d) : Delta9 14 d < (Q 14 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_14]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_14 (d : ℤ) (hd : 4493 ≤ d) : Delta9 14 d ≠ Q 14 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_14]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (-2332)*d + (-8857) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_15 (d : ℤ) : Q 15 d = 9 * d ^ 2 + (-24) * d + (-60) := by
  have hc : ((36 - 36 * (15 : ℤ)) - (6 - 2 * (15 : ℤ)) ^ 2) / 18 = -60 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_15 (d : ℤ) (hd : 4493 ≤ d) : (Q 15 d - 1) ^ 2 < Delta9 15 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_15]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_15 (d : ℤ) (hd : 4493 ≤ d) : Delta9 15 d < (Q 15 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_15]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_15 (d : ℤ) (hd : 4493 ≤ d) : Delta9 15 d ≠ Q 15 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_15]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -2880*d + (-10080) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_16 (d : ℤ) : Q 16 d = 9 * d ^ 2 + (-26) * d + (-68) := by
  have hc : ((36 - 36 * (16 : ℤ)) - (6 - 2 * (16 : ℤ)) ^ 2) / 18 = -68 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_16 (d : ℤ) (hd : 4493 ≤ d) : (Q 16 d - 1) ^ 2 < Delta9 16 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_16]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_16 (d : ℤ) (hd : 4493 ≤ d) : Delta9 16 d < (Q 16 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_16]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_16 (d : ℤ) (hd : 4493 ≤ d) : Delta9 16 d ≠ Q 16 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_16]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-3536)*d + (-11536) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_17 (d : ℤ) : Q 17 d = 9 * d ^ 2 + (-28) * d + (-76) := by
  have hc : ((36 - 36 * (17 : ℤ)) - (6 - 2 * (17 : ℤ)) ^ 2) / 18 = -76 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_17 (d : ℤ) (hd : 4493 ≤ d) : (Q 17 d - 1) ^ 2 < Delta9 17 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_17]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_17 (d : ℤ) (hd : 4493 ≤ d) : Delta9 17 d < (Q 17 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_17]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_17 (d : ℤ) (hd : 4493 ≤ d) : Delta9 17 d ≠ Q 17 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_17]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-4256)*d + (-13120) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_18 (d : ℤ) : Q 18 d = 9 * d ^ 2 + (-30) * d + (-84) := by
  have hc : ((36 - 36 * (18 : ℤ)) - (6 - 2 * (18 : ℤ)) ^ 2) / 18 = -84 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_18 (d : ℤ) (hd : 4493 ≤ d) : (Q 18 d - 1) ^ 2 < Delta9 18 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_18]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_18 (d : ℤ) (hd : 4493 ≤ d) : Delta9 18 d < (Q 18 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_18]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_18 (d : ℤ) (hd : 4493 ≤ d) : Delta9 18 d ≠ Q 18 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_18]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -5040*d + (-14832) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_19 (d : ℤ) : Q 19 d = 9 * d ^ 2 + (-32) * d + (-93) := by
  have hc : ((36 - 36 * (19 : ℤ)) - (6 - 2 * (19 : ℤ)) ^ 2) / 18 = -93 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_19 (d : ℤ) (hd : 4493 ≤ d) : (Q 19 d - 1) ^ 2 < Delta9 19 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_19]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_19 (d : ℤ) (hd : 4493 ≤ d) : Delta9 19 d < (Q 19 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_19]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_19 (d : ℤ) (hd : 4493 ≤ d) : Delta9 19 d ≠ Q 19 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_19]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (-5952)*d + (-16857) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_20 (d : ℤ) : Q 20 d = 9 * d ^ 2 + (-34) * d + (-103) := by
  have hc : ((36 - 36 * (20 : ℤ)) - (6 - 2 * (20 : ℤ)) ^ 2) / 18 = -103 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_20 (d : ℤ) (hd : 4493 ≤ d) : (Q 20 d - 1) ^ 2 < Delta9 20 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_20]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_20 (d : ℤ) (hd : 4493 ≤ d) : Delta9 20 d < (Q 20 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_20]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_20 (d : ℤ) (hd : 4493 ≤ d) : Delta9 20 d ≠ Q 20 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_20]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (-7004)*d + (-19249) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_21 (d : ℤ) : Q 21 d = 9 * d ^ 2 + (-36) * d + (-112) := by
  have hc : ((36 - 36 * (21 : ℤ)) - (6 - 2 * (21 : ℤ)) ^ 2) / 18 = -112 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_21 (d : ℤ) (hd : 4493 ≤ d) : (Q 21 d - 1) ^ 2 < Delta9 21 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_21]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_21 (d : ℤ) (hd : 4493 ≤ d) : Delta9 21 d < (Q 21 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_21]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_21 (d : ℤ) (hd : 4493 ≤ d) : Delta9 21 d ≠ Q 21 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_21]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -8064*d + (-21616) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_22 (d : ℤ) : Q 22 d = 9 * d ^ 2 + (-38) * d + (-123) := by
  have hc : ((36 - 36 * (22 : ℤ)) - (6 - 2 * (22 : ℤ)) ^ 2) / 18 = -123 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_22 (d : ℤ) (hd : 4493 ≤ d) : (Q 22 d - 1) ^ 2 < Delta9 22 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_22]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_22 (d : ℤ) (hd : 4493 ≤ d) : Delta9 22 d < (Q 22 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_22]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_22 (d : ℤ) (hd : 4493 ≤ d) : Delta9 22 d ≠ Q 22 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_22]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (-9348)*d + (-24633) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_23 (d : ℤ) : Q 23 d = 9 * d ^ 2 + (-40) * d + (-133) := by
  have hc : ((36 - 36 * (23 : ℤ)) - (6 - 2 * (23 : ℤ)) ^ 2) / 18 = -133 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_23 (d : ℤ) (hd : 4493 ≤ d) : (Q 23 d - 1) ^ 2 < Delta9 23 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_23]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_23 (d : ℤ) (hd : 4493 ≤ d) : Delta9 23 d < (Q 23 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_23]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_23 (d : ℤ) (hd : 4493 ≤ d) : Delta9 23 d ≠ Q 23 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_23]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (-10640)*d + (-27625); < 0 on [4493,5322], > 0 from 5323
  rcases le_or_lt d 5322 with h1 | h1
  · have h2 : (0 : ℤ) ≤ 5322 - d := by linarith
    first
    | linarith [mul_nonneg h0 h2]
    | nlinarith [mul_nonneg h0 h2]
  · have h2 : (0 : ℤ) ≤ d - 5323 := by linarith
    first
    | linarith [mul_nonneg h2 h2, h2]
    | nlinarith [mul_nonneg h2 h2, h2]
theorem Q_24 (d : ℤ) : Q 24 d = 9 * d ^ 2 + (-42) * d + (-144) := by
  have hc : ((36 - 36 * (24 : ℤ)) - (6 - 2 * (24 : ℤ)) ^ 2) / 18 = -144 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_24 (d : ℤ) (hd : 4493 ≤ d) : (Q 24 d - 1) ^ 2 < Delta9 24 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_24]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_24 (d : ℤ) (hd : 4493 ≤ d) : Delta9 24 d < (Q 24 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_24]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_24 (d : ℤ) (hd : 4493 ≤ d) : Delta9 24 d ≠ Q 24 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_24]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -12096*d + (-31104) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_25 (d : ℤ) : Q 25 d = 9 * d ^ 2 + (-44) * d + (-156) := by
  have hc : ((36 - 36 * (25 : ℤ)) - (6 - 2 * (25 : ℤ)) ^ 2) / 18 = -156 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_25 (d : ℤ) (hd : 4493 ≤ d) : (Q 25 d - 1) ^ 2 < Delta9 25 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_25]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_25 (d : ℤ) (hd : 4493 ≤ d) : Delta9 25 d < (Q 25 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_25]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_25 (d : ℤ) (hd : 4493 ≤ d) : Delta9 25 d ≠ Q 25 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_25]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-13728)*d + (-35136) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_26 (d : ℤ) : Q 26 d = 9 * d ^ 2 + (-46) * d + (-168) := by
  have hc : ((36 - 36 * (26 : ℤ)) - (6 - 2 * (26 : ℤ)) ^ 2) / 18 = -168 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_26 (d : ℤ) (hd : 4493 ≤ d) : (Q 26 d - 1) ^ 2 < Delta9 26 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_26]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_26 (d : ℤ) (hd : 4493 ≤ d) : Delta9 26 d < (Q 26 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_26]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_26 (d : ℤ) (hd : 4493 ≤ d) : Delta9 26 d ≠ Q 26 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_26]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-15456)*d + (-39456) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_27 (d : ℤ) : Q 27 d = 9 * d ^ 2 + (-48) * d + (-180) := by
  have hc : ((36 - 36 * (27 : ℤ)) - (6 - 2 * (27 : ℤ)) ^ 2) / 18 = -180 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_27 (d : ℤ) (hd : 4493 ≤ d) : (Q 27 d - 1) ^ 2 < Delta9 27 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_27]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_27 (d : ℤ) (hd : 4493 ≤ d) : Delta9 27 d < (Q 27 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_27]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_27 (d : ℤ) (hd : 4493 ≤ d) : Delta9 27 d ≠ Q 27 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_27]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -17280*d + (-44064) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_28 (d : ℤ) : Q 28 d = 9 * d ^ 2 + (-50) * d + (-193) := by
  have hc : ((36 - 36 * (28 : ℤ)) - (6 - 2 * (28 : ℤ)) ^ 2) / 18 = -193 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_28 (d : ℤ) (hd : 4493 ≤ d) : (Q 28 d - 1) ^ 2 < Delta9 28 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_28]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_28 (d : ℤ) (hd : 4493 ≤ d) : Delta9 28 d < (Q 28 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_28]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_28 (d : ℤ) (hd : 4493 ≤ d) : Delta9 28 d ≠ Q 28 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_28]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (-19300)*d + (-49345); < 0 on [4493,9652], > 0 from 9653
  rcases le_or_lt d 9652 with h1 | h1
  · have h2 : (0 : ℤ) ≤ 9652 - d := by linarith
    first
    | linarith [mul_nonneg h0 h2]
    | nlinarith [mul_nonneg h0 h2]
  · have h2 : (0 : ℤ) ≤ d - 9653 := by linarith
    first
    | linarith [mul_nonneg h2 h2, h2]
    | nlinarith [mul_nonneg h2 h2, h2]
theorem Q_29 (d : ℤ) : Q 29 d = 9 * d ^ 2 + (-52) * d + (-207) := by
  have hc : ((36 - 36 * (29 : ℤ)) - (6 - 2 * (29 : ℤ)) ^ 2) / 18 = -207 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_29 (d : ℤ) (hd : 4493 ≤ d) : (Q 29 d - 1) ^ 2 < Delta9 29 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_29]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_29 (d : ℤ) (hd : 4493 ≤ d) : Delta9 29 d < (Q 29 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_29]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_29 (d : ℤ) (hd : 4493 ≤ d) : Delta9 29 d ≠ Q 29 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_29]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (-21528)*d + (-55377) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_30 (d : ℤ) : Q 30 d = 9 * d ^ 2 + (-54) * d + (-220) := by
  have hc : ((36 - 36 * (30 : ℤ)) - (6 - 2 * (30 : ℤ)) ^ 2) / 18 = -220 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_30 (d : ℤ) (hd : 4493 ≤ d) : (Q 30 d - 1) ^ 2 < Delta9 30 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_30]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_30 (d : ℤ) (hd : 4493 ≤ d) : Delta9 30 d < (Q 30 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_30]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_30 (d : ℤ) (hd : 4493 ≤ d) : Delta9 30 d ≠ Q 30 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_30]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -23760*d + (-61360) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_31 (d : ℤ) : Q 31 d = 9 * d ^ 2 + (-56) * d + (-235) := by
  have hc : ((36 - 36 * (31 : ℤ)) - (6 - 2 * (31 : ℤ)) ^ 2) / 18 = -235 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_31 (d : ℤ) (hd : 4493 ≤ d) : (Q 31 d - 1) ^ 2 < Delta9 31 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_31]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_31 (d : ℤ) (hd : 4493 ≤ d) : Delta9 31 d < (Q 31 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_31]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_31 (d : ℤ) (hd : 4493 ≤ d) : Delta9 31 d ≠ Q 31 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_31]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (-26320)*d + (-68617) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_32 (d : ℤ) : Q 32 d = 9 * d ^ 2 + (-58) * d + (-249) := by
  have hc : ((36 - 36 * (32 : ℤ)) - (6 - 2 * (32 : ℤ)) ^ 2) / 18 = -249 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_32 (d : ℤ) (hd : 4493 ≤ d) : (Q 32 d - 1) ^ 2 < Delta9 32 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_32]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_32 (d : ℤ) (hd : 4493 ≤ d) : Delta9 32 d < (Q 32 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_32]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_32 (d : ℤ) (hd : 4493 ≤ d) : Delta9 32 d ≠ Q 32 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_32]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (-28884)*d + (-75825); < 0 on [4493,14444], > 0 from 14445
  rcases le_or_lt d 14444 with h1 | h1
  · have h2 : (0 : ℤ) ≤ 14444 - d := by linarith
    first
    | linarith [mul_nonneg h0 h2]
    | nlinarith [mul_nonneg h0 h2]
  · have h2 : (0 : ℤ) ≤ d - 14445 := by linarith
    first
    | linarith [mul_nonneg h2 h2, h2]
    | nlinarith [mul_nonneg h2 h2, h2]
theorem Q_33 (d : ℤ) : Q 33 d = 9 * d ^ 2 + (-60) * d + (-264) := by
  have hc : ((36 - 36 * (33 : ℤ)) - (6 - 2 * (33 : ℤ)) ^ 2) / 18 = -264 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_33 (d : ℤ) (hd : 4493 ≤ d) : (Q 33 d - 1) ^ 2 < Delta9 33 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_33]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_33 (d : ℤ) (hd : 4493 ≤ d) : Delta9 33 d < (Q 33 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_33]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_33 (d : ℤ) (hd : 4493 ≤ d) : Delta9 33 d ≠ Q 33 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_33]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -31680*d + (-83952) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_34 (d : ℤ) : Q 34 d = 9 * d ^ 2 + (-62) * d + (-280) := by
  have hc : ((36 - 36 * (34 : ℤ)) - (6 - 2 * (34 : ℤ)) ^ 2) / 18 = -280 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_34 (d : ℤ) (hd : 4493 ≤ d) : (Q 34 d - 1) ^ 2 < Delta9 34 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_34]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_34 (d : ℤ) (hd : 4493 ≤ d) : Delta9 34 d < (Q 34 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_34]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_34 (d : ℤ) (hd : 4493 ≤ d) : Delta9 34 d ≠ Q 34 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_34]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-34720)*d + (-93088) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_35 (d : ℤ) : Q 35 d = 9 * d ^ 2 + (-64) * d + (-296) := by
  have hc : ((36 - 36 * (35 : ℤ)) - (6 - 2 * (35 : ℤ)) ^ 2) / 18 = -296 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_35 (d : ℤ) (hd : 4493 ≤ d) : (Q 35 d - 1) ^ 2 < Delta9 35 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_35]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_35 (d : ℤ) (hd : 4493 ≤ d) : Delta9 35 d < (Q 35 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_35]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_35 (d : ℤ) (hd : 4493 ≤ d) : Delta9 35 d ≠ Q 35 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_35]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-37888)*d + (-102736); < 0 on [4493,4738], > 0 from 4739
  rcases le_or_lt d 4738 with h1 | h1
  · have h2 : (0 : ℤ) ≤ 4738 - d := by linarith
    first
    | linarith [mul_nonneg h0 h2]
    | nlinarith [mul_nonneg h0 h2]
  · have h2 : (0 : ℤ) ≤ d - 4739 := by linarith
    first
    | linarith [mul_nonneg h2 h2, h2]
    | nlinarith [mul_nonneg h2 h2, h2]
theorem Q_36 (d : ℤ) : Q 36 d = 9 * d ^ 2 + (-66) * d + (-312) := by
  have hc : ((36 - 36 * (36 : ℤ)) - (6 - 2 * (36 : ℤ)) ^ 2) / 18 = -312 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_36 (d : ℤ) (hd : 4493 ≤ d) : (Q 36 d - 1) ^ 2 < Delta9 36 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_36]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_36 (d : ℤ) (hd : 4493 ≤ d) : Delta9 36 d < (Q 36 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_36]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_36 (d : ℤ) (hd : 4493 ≤ d) : Delta9 36 d ≠ Q 36 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_36]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -41184*d + (-112896) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_37 (d : ℤ) : Q 37 d = 9 * d ^ 2 + (-68) * d + (-329) := by
  have hc : ((36 - 36 * (37 : ℤ)) - (6 - 2 * (37 : ℤ)) ^ 2) / 18 = -329 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_37 (d : ℤ) (hd : 4493 ≤ d) : (Q 37 d - 1) ^ 2 < Delta9 37 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_37]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_37 (d : ℤ) (hd : 4493 ≤ d) : Delta9 37 d < (Q 37 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_37]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_37 (d : ℤ) (hd : 4493 ≤ d) : Delta9 37 d ≠ Q 37 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_37]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (-44744)*d + (-124225); < 0 on [4493,22374], > 0 from 22375
  rcases le_or_lt d 22374 with h1 | h1
  · have h2 : (0 : ℤ) ≤ 22374 - d := by linarith
    first
    | linarith [mul_nonneg h0 h2]
    | nlinarith [mul_nonneg h0 h2]
  · have h2 : (0 : ℤ) ≤ d - 22375 := by linarith
    first
    | linarith [mul_nonneg h2 h2, h2]
    | nlinarith [mul_nonneg h2 h2, h2]
theorem Q_38 (d : ℤ) : Q 38 d = 9 * d ^ 2 + (-70) * d + (-347) := by
  have hc : ((36 - 36 * (38 : ℤ)) - (6 - 2 * (38 : ℤ)) ^ 2) / 18 = -347 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_38 (d : ℤ) (hd : 4493 ≤ d) : (Q 38 d - 1) ^ 2 < Delta9 38 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_38]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_38 (d : ℤ) (hd : 4493 ≤ d) : Delta9 38 d < (Q 38 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_38]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_38 (d : ℤ) (hd : 4493 ≤ d) : Delta9 38 d ≠ Q 38 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_38]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (-48580)*d + (-136825) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_39 (d : ℤ) : Q 39 d = 9 * d ^ 2 + (-72) * d + (-364) := by
  have hc : ((36 - 36 * (39 : ℤ)) - (6 - 2 * (39 : ℤ)) ^ 2) / 18 = -364 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_39 (d : ℤ) (hd : 4493 ≤ d) : (Q 39 d - 1) ^ 2 < Delta9 39 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_39]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_39 (d : ℤ) (hd : 4493 ≤ d) : Delta9 39 d < (Q 39 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_39]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_39 (d : ℤ) (hd : 4493 ≤ d) : Delta9 39 d ≠ Q 39 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_39]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -52416*d + (-149344) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_40 (d : ℤ) : Q 40 d = 9 * d ^ 2 + (-74) * d + (-383) := by
  have hc : ((36 - 36 * (40 : ℤ)) - (6 - 2 * (40 : ℤ)) ^ 2) / 18 = -383 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_40 (d : ℤ) (hd : 4493 ≤ d) : (Q 40 d - 1) ^ 2 < Delta9 40 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_40]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_40 (d : ℤ) (hd : 4493 ≤ d) : Delta9 40 d < (Q 40 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_40]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_40 (d : ℤ) (hd : 4493 ≤ d) : Delta9 40 d ≠ Q 40 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_40]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 14*d^2 + (-56684)*d + (-163969) > 0 for d ≥ 4493
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem Q_41 (d : ℤ) : Q 41 d = 9 * d ^ 2 + (-76) * d + (-401) := by
  have hc : ((36 - 36 * (41 : ℤ)) - (6 - 2 * (41 : ℤ)) ^ 2) / 18 = -401 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_41 (d : ℤ) (hd : 4493 ≤ d) : (Q 41 d - 1) ^ 2 < Delta9 41 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_41]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_41 (d : ℤ) (hd : 4493 ≤ d) : Delta9 41 d < (Q 41 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_41]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_41 (d : ℤ) (hd : 4493 ≤ d) : Delta9 41 d ≠ Q 41 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_41]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 2*d^2 + (-60952)*d + (-178513); < 0 on [4493,30478], > 0 from 30479
  rcases le_or_lt d 30478 with h1 | h1
  · have h2 : (0 : ℤ) ≤ 30478 - d := by linarith
    first
    | linarith [mul_nonneg h0 h2]
    | nlinarith [mul_nonneg h0 h2]
  · have h2 : (0 : ℤ) ≤ d - 30479 := by linarith
    first
    | linarith [mul_nonneg h2 h2, h2]
    | nlinarith [mul_nonneg h2 h2, h2]
theorem Q_42 (d : ℤ) : Q 42 d = 9 * d ^ 2 + (-78) * d + (-420) := by
  have hc : ((36 - 36 * (42 : ℤ)) - (6 - 2 * (42 : ℤ)) ^ 2) / 18 = -420 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_42 (d : ℤ) (hd : 4493 ≤ d) : (Q 42 d - 1) ^ 2 < Delta9 42 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_42]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_42 (d : ℤ) (hd : 4493 ≤ d) : Delta9 42 d < (Q 42 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_42]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_42 (d : ℤ) (hd : 4493 ≤ d) : Delta9 42 d ≠ Q 42 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_42]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -65520*d + (-194544) < 0
  first
  | linarith [h0]
  | nlinarith [h0]
theorem Q_43 (d : ℤ) : Q 43 d = 9 * d ^ 2 + (-80) * d + (-440) := by
  have hc : ((36 - 36 * (43 : ℤ)) - (6 - 2 * (43 : ℤ)) ^ 2) / 18 = -440 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_43 (d : ℤ) (hd : 4493 ≤ d) : (Q 43 d - 1) ^ 2 < Delta9 43 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_43]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_43 (d : ℤ) (hd : 4493 ≤ d) : Delta9 43 d < (Q 43 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_43]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_43 (d : ℤ) (hd : 4493 ≤ d) : Delta9 43 d ≠ Q 43 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_43]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-70400)*d + (-212176); < 0 on [4493,8803], > 0 from 8804
  rcases le_or_lt d 8803 with h1 | h1
  · have h2 : (0 : ℤ) ≤ 8803 - d := by linarith
    first
    | linarith [mul_nonneg h0 h2]
    | nlinarith [mul_nonneg h0 h2]
  · have h2 : (0 : ℤ) ≤ d - 8804 := by linarith
    first
    | linarith [mul_nonneg h2 h2, h2]
    | nlinarith [mul_nonneg h2 h2, h2]
theorem Q_44 (d : ℤ) : Q 44 d = 9 * d ^ 2 + (-82) * d + (-460) := by
  have hc : ((36 - 36 * (44 : ℤ)) - (6 - 2 * (44 : ℤ)) ^ 2) / 18 = -460 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_44 (d : ℤ) (hd : 4493 ≤ d) : (Q 44 d - 1) ^ 2 < Delta9 44 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_44]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_44 (d : ℤ) (hd : 4493 ≤ d) : Delta9 44 d < (Q 44 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_44]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_44 (d : ℤ) (hd : 4493 ≤ d) : Delta9 44 d ≠ Q 44 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_44]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = 8*d^2 + (-75440)*d + (-230608); < 0 on [4493,9433], > 0 from 9434
  rcases le_or_lt d 9433 with h1 | h1
  · have h2 : (0 : ℤ) ≤ 9433 - d := by linarith
    first
    | linarith [mul_nonneg h0 h2]
    | nlinarith [mul_nonneg h0 h2]
  · have h2 : (0 : ℤ) ≤ d - 9434 := by linarith
    first
    | linarith [mul_nonneg h2 h2, h2]
    | nlinarith [mul_nonneg h2 h2, h2]
theorem Q_45 (d : ℤ) : Q 45 d = 9 * d ^ 2 + (-84) * d + (-480) := by
  have hc : ((36 - 36 * (45 : ℤ)) - (6 - 2 * (45 : ℤ)) ^ 2) / 18 = -480 := by
    first | decide | norm_num | rfl
  unfold Q
  rw [hc]
  ring
theorem trap_lo_45 (d : ℤ) (hd : 4493 ≤ d) : (Q 45 d - 1) ^ 2 < Delta9 45 d := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_45]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem trap_up_45 (d : ℤ) (hd : 4493 ≤ d) : Delta9 45 d < (Q 45 d + 1) ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_45]
  unfold Delta9 Delta
  first
  | linarith [mul_nonneg h0 h0, h0]
  | nlinarith [mul_nonneg h0 h0, h0]
theorem ne_45 (d : ℤ) (hd : 4493 ≤ d) : Delta9 45 d ≠ Q 45 d ^ 2 := by
  have h0 : (0 : ℤ) ≤ d - 4493 := by linarith
  rw [Q_45]
  unfold Delta9 Delta
  intro h
  -- Delta9 - Q^2 = -80640*d + (-249840) < 0
  first
  | linarith [h0]
  | nlinarith [h0]

/-- Ben's Step 1 statement (Runge squeeze), unchanged. -/
theorem delta9_not_sq_large (m d : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 45) (hd : 4493 ≤ d) :
    (Q m d - 1) ^ 2 < Delta9 m d ∧ Delta9 m d < (Q m d + 1) ^ 2 ∧ Delta9 m d ≠ (Q m d) ^ 2 := by
  interval_cases m
  exacts [⟨trap_lo_1 d hd, trap_up_1 d hd, ne_1 d hd⟩,
    ⟨trap_lo_2 d hd, trap_up_2 d hd, ne_2 d hd⟩,
    ⟨trap_lo_3 d hd, trap_up_3 d hd, ne_3 d hd⟩,
    ⟨trap_lo_4 d hd, trap_up_4 d hd, ne_4 d hd⟩,
    ⟨trap_lo_5 d hd, trap_up_5 d hd, ne_5 d hd⟩,
    ⟨trap_lo_6 d hd, trap_up_6 d hd, ne_6 d hd⟩,
    ⟨trap_lo_7 d hd, trap_up_7 d hd, ne_7 d hd⟩,
    ⟨trap_lo_8 d hd, trap_up_8 d hd, ne_8 d hd⟩,
    ⟨trap_lo_9 d hd, trap_up_9 d hd, ne_9 d hd⟩,
    ⟨trap_lo_10 d hd, trap_up_10 d hd, ne_10 d hd⟩,
    ⟨trap_lo_11 d hd, trap_up_11 d hd, ne_11 d hd⟩,
    ⟨trap_lo_12 d hd, trap_up_12 d hd, ne_12 d hd⟩,
    ⟨trap_lo_13 d hd, trap_up_13 d hd, ne_13 d hd⟩,
    ⟨trap_lo_14 d hd, trap_up_14 d hd, ne_14 d hd⟩,
    ⟨trap_lo_15 d hd, trap_up_15 d hd, ne_15 d hd⟩,
    ⟨trap_lo_16 d hd, trap_up_16 d hd, ne_16 d hd⟩,
    ⟨trap_lo_17 d hd, trap_up_17 d hd, ne_17 d hd⟩,
    ⟨trap_lo_18 d hd, trap_up_18 d hd, ne_18 d hd⟩,
    ⟨trap_lo_19 d hd, trap_up_19 d hd, ne_19 d hd⟩,
    ⟨trap_lo_20 d hd, trap_up_20 d hd, ne_20 d hd⟩,
    ⟨trap_lo_21 d hd, trap_up_21 d hd, ne_21 d hd⟩,
    ⟨trap_lo_22 d hd, trap_up_22 d hd, ne_22 d hd⟩,
    ⟨trap_lo_23 d hd, trap_up_23 d hd, ne_23 d hd⟩,
    ⟨trap_lo_24 d hd, trap_up_24 d hd, ne_24 d hd⟩,
    ⟨trap_lo_25 d hd, trap_up_25 d hd, ne_25 d hd⟩,
    ⟨trap_lo_26 d hd, trap_up_26 d hd, ne_26 d hd⟩,
    ⟨trap_lo_27 d hd, trap_up_27 d hd, ne_27 d hd⟩,
    ⟨trap_lo_28 d hd, trap_up_28 d hd, ne_28 d hd⟩,
    ⟨trap_lo_29 d hd, trap_up_29 d hd, ne_29 d hd⟩,
    ⟨trap_lo_30 d hd, trap_up_30 d hd, ne_30 d hd⟩,
    ⟨trap_lo_31 d hd, trap_up_31 d hd, ne_31 d hd⟩,
    ⟨trap_lo_32 d hd, trap_up_32 d hd, ne_32 d hd⟩,
    ⟨trap_lo_33 d hd, trap_up_33 d hd, ne_33 d hd⟩,
    ⟨trap_lo_34 d hd, trap_up_34 d hd, ne_34 d hd⟩,
    ⟨trap_lo_35 d hd, trap_up_35 d hd, ne_35 d hd⟩,
    ⟨trap_lo_36 d hd, trap_up_36 d hd, ne_36 d hd⟩,
    ⟨trap_lo_37 d hd, trap_up_37 d hd, ne_37 d hd⟩,
    ⟨trap_lo_38 d hd, trap_up_38 d hd, ne_38 d hd⟩,
    ⟨trap_lo_39 d hd, trap_up_39 d hd, ne_39 d hd⟩,
    ⟨trap_lo_40 d hd, trap_up_40 d hd, ne_40 d hd⟩,
    ⟨trap_lo_41 d hd, trap_up_41 d hd, ne_41 d hd⟩,
    ⟨trap_lo_42 d hd, trap_up_42 d hd, ne_42 d hd⟩,
    ⟨trap_lo_43 d hd, trap_up_43 d hd, ne_43 d hd⟩,
    ⟨trap_lo_44 d hd, trap_up_44 d hd, ne_44 d hd⟩,
    ⟨trap_lo_45 d hd, trap_up_45 d hd, ne_45 d hd⟩]

/-- `Q m d ≥ 0` in the large range (needed to read off `3|s| = Q` from the squeeze). -/
theorem Q_nonneg (m d : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ 44) (hd : 4493 ≤ d) : 0 ≤ Q m d := by
  unfold Q
  have ht : -18000 ≤ (36 - 36 * m) - (6 - 2 * m) ^ 2 := by nlinarith
  have hc : -1000 ≤ ((36 - 36 * m) - (6 - 2 * m) ^ 2) / 18 := by
    generalize (36 - 36 * m) - (6 - 2 * m) ^ 2 = X at ht ⊢
    omega
  have hd0 : (0 : ℤ) ≤ d := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hm2 hd0, mul_le_mul_of_nonneg_right hd hd0]

/-- Integer squeeze: a square strictly between `(q-1)^2` and `(q+1)^2`, other than `q^2`,
does not exist. -/
theorem squeeze (q t D : ℤ) (ht : 0 ≤ t) (hq : 0 ≤ q) (h1 : (q - 1) ^ 2 < D)
    (h2 : D < (q + 1) ^ 2) (hD : D = t ^ 2) (hne : D ≠ q ^ 2) : False := by
  subst hD
  have a : q - 1 < t := by
    by_contra h
    push_neg at h
    have : t * t ≤ (q - 1) * (q - 1) := mul_self_le_mul_self ht h
    nlinarith
  have b : t < q + 1 := by
    by_contra h
    push_neg at h
    have : (q + 1) * (q + 1) ≤ t * t := mul_self_le_mul_self (by linarith) h
    nlinarith
  have hq' : t = q := by omega
  exact hne (by rw [hq'])

end Conjecture3.Regime2
