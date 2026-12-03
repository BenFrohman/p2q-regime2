#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Generates the shard files for the sharded kernel check of `BoxEmpty 7 9`.

The generator is NOT trusted: it only writes Lean statements of the form
`segB <f> a n = true := by decide +kernel`. The kernel evaluates every shard; the final theorem
`PhiSigmaBox.Real.box_empty_7_9` is accepted only if the kernel accepts the glue proof in
`PhiSigmaBox/Box79/Main.lean`, which uses exactly these statements. Nothing is written by hand.

Usage: python3 scripts/gen_box79_shards.py   (writes PhiSigmaBox/Box79/*.lean and shards.json)
"""
import json, os

HDR = """/-
Copyright (c) 2026 Benjamin Stanley Frohman.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
"""
# level 1: loop over r1 in [2, 60) for dfs c7 2000 9 2 1 1 1 (the stop test fires at r1 = 60)
L1_STOP = 60
# (start, count) segments; ("L2", r1, stop2, [(start,count),...]) = r1 handled through its own loop
L1 = [(2, 27), ("L2", 29, 68, [(30, 7), (37, 1), (38, 3), (41, 1), (42, 1), (43, 1), (44, 24)]),
      (30, 1), ("L2", 31, 67, [(32, 5), (37, 1), (38, 3), (41, 1), (42, 1), (43, 1), (44, 23)]),
      (32, 5), (37, 1), (38, 22)]

def main():
    os.makedirs("PhiSigmaBox/Box79", exist_ok=True)
    shards = []   # (module, theorem, statement)
    l1_pieces = []  # (kind, a, n, theorem-name)
    def emit(mod, thm, stmt):
        body = HDR + "import PhiSigmaBox.Box79.Defs\n\nnamespace PhiSigmaBox.Real.B79\n\n" \
            f"theorem {thm} : {stmt} = true := by decide +kernel\n\nend PhiSigmaBox.Real.B79\n"
        open(f"PhiSigmaBox/Box79/{mod}.lean", "w").write(body)
        shards.append(mod)
    for seg in L1:
        if seg[0] != "L2":
            a, n = seg
            mod, thm = f"S1_{a}_{n}", f"s1_{a}_{n}"
            emit(mod, thm, f"segB lvl1 {a} {n}")
            l1_pieces.append(("D", a, n, thm, mod))
        else:
            _, r1, stop2, parts = seg
            ps = []
            lo = r1 + 1
            for (a, n) in parts:
                assert a == lo, (r1, a, lo)
                lo = a + n
                mod, thm = f"S2_{r1}_{a}_{n}", f"s2_{r1}_{a}_{n}"
                emit(mod, thm, f"segB (lvl2 {r1}) {a} {n}")
                ps.append((a, n, thm, mod))
            assert lo == stop2, (r1, lo, stop2)
            l1_pieces.append(("L", r1, ps, stop2))
    # contiguity of level 1
    pos = 2
    for p in l1_pieces:
        if p[0] == "D": assert p[1] == pos; pos += p[2]
        else: assert p[1] == pos; pos += 1
    assert pos == L1_STOP
    # Main.lean
    out = HDR + "import PhiSigmaBox.RealBox\nimport PhiSigmaBox.Box79.Defs\n"
    for m in shards: out += f"import PhiSigmaBox.Box79.{m}\n"
    out += """
/-!
# PhiSigmaBox.Box79.Main: `BoxEmpty 7 9`, assembled from kernel-checked shards

Every shard is a statement `segB f a n = true` proved by `decide +kernel` (core `Nat`/`Bool`/`List`
only) in its own module, built in its own CI job. This file only glues them with the
sound `dfs` search of `PhiSigmaBox/RealBox.lean`. Nothing is written by hand. If any shard fails,
this file does not compile and `BoxEmpty 7 9` stays open.
-/

namespace PhiSigmaBox.Real.B79

"""
    # level-2 theorems
    for p in l1_pieces:
        if p[0] != "L": continue
        _, r1, ps, stop2 = p
        out += f"/-- `dfs` for the first prime `{r1}`: the second prime runs through `[{r1+1}, {stop2})`. -/\n"
        out += f"theorem dfs_{r1} : dfs c7 2000 8 ({r1}+1) (1*{r1}) (1*({r1}+1)) (1*({r1}-1)) = true := by\n"
        out += f"  have hseg : segB (lvl2 {r1}) {r1+1} {stop2-r1-1} = true := by\n"
        # chain joins
        expr = None
        cur_a, cur_n = ps[0][0], ps[0][1]
        expr = f"{ps[0][2]}"
        for (a, n, thm, _) in ps[1:]:
            expr = f"(seg_join' _ {cur_n} {cur_a} {n} {a} (by decide) {expr} {thm})"
            cur_n += n
        out += f"    exact {expr}\n"
        out += f"  exact dfs_of_seg c7 2000 7 ({r1}+1) (1*{r1}) (1*({r1}+1)) (1*({r1}-1)) {stop2-r1-1} (by decide) hseg\n"
        out += f"    (by decide +kernel)\n\n"
        out += f"theorem lvl1_{r1} : segB lvl1 {r1} 1 = true := by\n"
        out += f"  have h := childB_of_dfs c7 2000 8 1 1 1 {r1} dfs_{r1} (by decide)\n"
        out += f"  simp [segB, lvl1, lvlG, h]\n\n"
    # level-1 chain
    cur_a, cur_n = 2, 0
    expr = None
    for p in l1_pieces:
        if p[0] == "D": a, n, thm = p[1], p[2], p[3]
        else: a, n, thm = p[1], 1, f"lvl1_{p[1]}"
        if expr is None:
            expr, cur_a, cur_n = thm, a, n
        else:
            expr = f"(seg_join' _ {cur_n} 2 {n} {a} (by decide) {expr} {thm})"
            cur_n += n
    out += f"theorem seg1 : segB lvl1 2 {L1_STOP-2} = true := by\n  exact {expr}\n\n"
    out += f"""theorem top : dfs c7 2000 9 2 1 1 1 = true :=
  dfs_of_seg c7 2000 8 2 1 1 1 {L1_STOP-2} (by decide) seg1 (by decide +kernel)

/-- **The real box `(7, 9)` is empty** (kernel-checked, assembled from shards). -/
theorem box_empty_7_9 : BoxEmpty 7 9 := boxEmpty_seven_of_dfs top

end PhiSigmaBox.Real.B79

#print axioms PhiSigmaBox.Real.B79.box_empty_7_9
"""
    open("PhiSigmaBox/Box79/Main.lean", "w").write(out)
    json.dump({"shards": shards}, open("PhiSigmaBox/Box79/shards.json", "w"), indent=1)
    print(len(shards), "shards")
main()
