/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import PhiSigmaBox.RealBox
import PhiSigmaBox.Box79.Defs
import PhiSigmaBox.Box79.S1_2_27
import PhiSigmaBox.Box79.S2_29_30_7
import PhiSigmaBox.Box79.S2_29_37_1
import PhiSigmaBox.Box79.S2_29_38_3
import PhiSigmaBox.Box79.S2_29_41_1
import PhiSigmaBox.Box79.S2_29_42_1
import PhiSigmaBox.Box79.S2_29_43_1
import PhiSigmaBox.Box79.S2_29_44_24
import PhiSigmaBox.Box79.S1_30_1
import PhiSigmaBox.Box79.S2_31_32_5
import PhiSigmaBox.Box79.S2_31_37_1
import PhiSigmaBox.Box79.S2_31_38_3
import PhiSigmaBox.Box79.S2_31_41_1
import PhiSigmaBox.Box79.S2_31_42_1
import PhiSigmaBox.Box79.S2_31_43_1
import PhiSigmaBox.Box79.S2_31_44_23
import PhiSigmaBox.Box79.S1_32_5
import PhiSigmaBox.Box79.S1_37_1
import PhiSigmaBox.Box79.S1_38_22

/-!
# PhiSigmaBox.Box79.Main: `BoxEmpty 7 9`, assembled from kernel-checked shards

Every shard is a statement `segB f a n = true` proved by `decide +kernel` (core `Nat`/`Bool`/`List`
only) in its own module, built in its own CI job. This file only glues them with the
sound `dfs` search of `PhiSigmaBox/RealBox.lean`. Nothing is written by hand. If any shard fails,
this file does not compile and `BoxEmpty 7 9` stays open.
-/

namespace PhiSigmaBox.Real.B79

/-- `dfs` for the first prime `29`: the second prime runs through `[30, 68)`. -/
theorem dfs_29 : dfs c7 2000 8 (29+1) (1*29) (1*(29+1)) (1*(29-1)) = true := by
  have hseg : segB (lvl2 29) 30 38 = true := by
    exact (seg_join' _ 14 30 24 44 (by decide) (seg_join' _ 13 30 1 43 (by decide) (seg_join' _ 12 30 1 42 (by decide) (seg_join' _ 11 30 1 41 (by decide) (seg_join' _ 8 30 3 38 (by decide) (seg_join' _ 7 30 1 37 (by decide) s2_29_30_7 s2_29_37_1) s2_29_38_3) s2_29_41_1) s2_29_42_1) s2_29_43_1) s2_29_44_24)
  exact dfs_of_seg c7 2000 7 (29+1) (1*29) (1*(29+1)) (1*(29-1)) 38 (by decide) hseg
    (by decide +kernel)

theorem lvl1_29 : segB lvl1 29 1 = true := by
  have h := childB_of_dfs c7 2000 8 1 1 1 29 dfs_29 (by decide)
  simp [segB, lvl1, lvlG, h]

/-- `dfs` for the first prime `31`: the second prime runs through `[32, 67)`. -/
theorem dfs_31 : dfs c7 2000 8 (31+1) (1*31) (1*(31+1)) (1*(31-1)) = true := by
  have hseg : segB (lvl2 31) 32 35 = true := by
    exact (seg_join' _ 12 32 23 44 (by decide) (seg_join' _ 11 32 1 43 (by decide) (seg_join' _ 10 32 1 42 (by decide) (seg_join' _ 9 32 1 41 (by decide) (seg_join' _ 6 32 3 38 (by decide) (seg_join' _ 5 32 1 37 (by decide) s2_31_32_5 s2_31_37_1) s2_31_38_3) s2_31_41_1) s2_31_42_1) s2_31_43_1) s2_31_44_23)
  exact dfs_of_seg c7 2000 7 (31+1) (1*31) (1*(31+1)) (1*(31-1)) 35 (by decide) hseg
    (by decide +kernel)

theorem lvl1_31 : segB lvl1 31 1 = true := by
  have h := childB_of_dfs c7 2000 8 1 1 1 31 dfs_31 (by decide)
  simp [segB, lvl1, lvlG, h]

theorem seg1 : segB lvl1 2 58 = true := by
  exact (seg_join' _ 36 2 22 38 (by decide) (seg_join' _ 35 2 1 37 (by decide) (seg_join' _ 30 2 5 32 (by decide) (seg_join' _ 29 2 1 31 (by decide) (seg_join' _ 28 2 1 30 (by decide) (seg_join' _ 27 2 1 29 (by decide) s1_2_27 lvl1_29) s1_30_1) lvl1_31) s1_32_5) s1_37_1) s1_38_22)

theorem top : dfs c7 2000 9 2 1 1 1 = true :=
  dfs_of_seg c7 2000 8 2 1 1 1 58 (by decide) seg1 (by decide +kernel)

/-- **The real box `(7, 9)` is empty** (kernel-checked, assembled from shards). -/
theorem box_empty_7_9 : BoxEmpty 7 9 := boxEmpty_seven_of_dfs top

end PhiSigmaBox.Real.B79

#print axioms PhiSigmaBox.Real.B79.box_empty_7_9
