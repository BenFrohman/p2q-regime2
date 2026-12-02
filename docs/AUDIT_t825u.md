# Audit of Ben's t825u source for `regime2_narrow_hensel_strip_empty` (private)

Source: `/workspace/regime2-v16/ben_t825u/body_verbatim.lean` (104 lines, sha256 318168418f78ccee2e519419b218b792a44834e9a34b179859d1429838735325).
Repo: BenFrohman/p2q-regime2-private (PRIVATE). Verbatim build: branch `ben-verbatim-t825u`, PR #4, file
`BenVerbatim/Regime2.lean` (file line = body line + 16). Only wrapper: copyright header, `import Mathlib`,
`namespace Conjecture3.Regime2.BenVerbatim` ... `end`. Toolchain `leanprover/lean4:v4.26.0`, Mathlib `v4.26.0`.

## Verdict
Ben's exact source does NOT compile (verbatim run 46778501441: 7 distinct failing places, 15 error messages). The theorem
statement is fine and the overall proof strategy is sound, but there is one real mathematical gap (`s ≥ 0` is never
established) and one fatal computational blocker (`checkSmallRange_true`). Every other failure is mechanical.

## Compiler errors (verbatim source) and diagnosis, body line numbers
| body line | tactic | compiler message (abridged) | diagnosis |
|---|---|---|---|
| 13 | `interval_cases m <;> ... <;> nlinarith` | `linarith failed to find a contradiction` for the third (`≠`) conjunct, cases m = 23, 28, 32, 35, 37, 41, 43, 44 | For these m, `Delta9 - Q^2 = A d² + B d + C` (A>0) changes sign at a non-integer root R_m > 4493 (R = 5322, 9652, 14444, 4738, 22374, 30478, 8803, 9433). `nlinarith` cannot prove `≠` across a sign change; needs `intro h` + split at R_m. The other 37 values of m and the two strict inequalities for all m are fine. |
| 40 | `decide` on `checkSmallRange` | `maximum recursion depth has been reached` | see "checkSmallRange" below |
| 46 | `exact_mod_cast hp.two_le` | `mod_cast has type (2:ℕ) ≤ p.toNat but is expected to have type (2:ℤ) ≤ p` | `p.toNat` is not `p` unless `0 ≤ p`. Fix: `have := hp.two_le; omega`. |
| 74 | `linear_combination -4 * m * hm_eq` | `ring failed, ring expressions not equal` | WRONG SIGN. s² − Δ = 4m(m r² − A r + B) so the coefficient must be `+4 * m`. |
| 78 | `h_lt1 : Q m d - 1 < 3 * s := by nlinarith` | `linarith failed` | MATH GAP: needs `0 ≤ s` (and the argument for `h_lt2` needs `0 ≤ Q m d`). Neither is proved anywhere in the source. |
| 94 | `rw [← Nat.isSquare_iff_isSqrt]` | `Unknown constant Nat.isSquare_iff_isSqrt` | name does not exist in the pinned Mathlib. Fix: avoid it, use `Nat.sqrt_eq'`. |
| 103 | `rw [hp_eq] at h_check` | `did not find an occurrence of the pattern r - d` | after the `simp only`, `h_check` still mentions `Nat.sqrt (Delta m d).toNat`, never `r` (the lemmas `h_num1`, `Int.mul_ediv_cancel_left`, `Int.mul_emod_right`, `beq_self_eq_true` were reported UNUSED). The link `↑(Nat.sqrt Δ.toNat) = s` is missing. |
| 82 (`· have hd_le`) | `split_ifs at h_check with h1 h2` then 3 bullets | `unsolved goals` (3 goals remain) | `split_ifs` produces 5 goals (Δ<0; s*s≠Δ; and 3 more for the `num1`/`num2` divisibility cases), only 3 bullets are given. |
Other steps compiled without error in the verbatim build: `hr_pos`, `hd_pos`, `hd_sq`, `h_expand`, `hm_eq`, `hm_ge1` (including `interval_cases d <;> nlinarith`), `hm_le45`, `h_lt2`, `h9s`, `hm_cast`, `hd_cast`, `h_disc_nonneg`, the `· omega` first branch. Names `Int.mul_emod_right`, `Bool.and_eq_false_iff`, `decide_eq_false_iff_not`, `beq_self_eq_true`, `Int.mul_ediv_cancel_left` resolve; `natAbs_sq` was never reached (inside the failing bullet) and `Nat.isSquare_iff_isSqrt` does not exist. Note: Lean continues after an error inside a nested `have … := by`, but an error at tactic top level (line 103) aborts the rest of that block, so `tauto` was never checked.

## Mathematical audit, step by step
1. `hp_pos`, `hr_pos`, `d := r − p ≥ 1`, `d² < 15 r` (from `d² < 15p`, `p<r`): correct.
2. `L p = r³ − (3d+1) r² + (3d²+2d) r − (d³+d²+12)`: correct (expand p = r − d).
3. `m := k − r + 3d + 1` with `L p = r² k` gives `m r² = A r − B` (A = 3d²+2d, B = d³+d²+12): correct.
4. `m ≥ 1`: correct. If `m ≤ 0` then `m r² ≤ 0` but `A r − B > 0` (uses `r ≥ d+2`; small d handled by `interval_cases d`). Compiled.
5. `m ≤ 45`: correct and slightly weaker than needed (true bound m ≤ 44, since A < 45 r). Compiled.
6. `s := 2 m r − A`, `s² = Δ(m,d)`: correct identity, but the printed proof used the wrong sign (`-4*m*hm_eq`).
7. Large range `d ≥ 4493`: the Runge squeeze needs `3s = Q` from `(Q−1)² < (3s)² < (Q+1)²`. This requires `0 ≤ 3s` and `0 ≤ Q+1`. `s = 2mr − A` MAY BE NEGATIVE a priori, and the source never proves `s ≥ 0`. Mathematically `s ≥ 0` is TRUE: `s·r = A r − 2B ≥ A(d+2) − 2B = d³+6d²+4d−24 > 0` for d ≥ 2, and d = 1 is impossible (`m r² = 5r − 14`, `m ≥ 1` has no solution). `Q ≥ 0` for d ≥ 4493, m ≤ 45: `Q ≥ 9d² − 84d − 480`. Both must be added.
8. Small range `d ≤ 4492`: `checkSmallRange` covers exactly 1 ≤ m ≤ 45 and 1 ≤ d ≤ 4492 (`List.range 45`, `List.range 4492` shifted by 1), which matches `hm_ge1`, `hm_le45`, `hd_pos`, `hd_le`. It tests the two roots `r = (A ± s')/(2m)` with `s' = Nat.sqrt Δ.toNat ≥ 0`.
   **Sign issue (answer to the question):** `s'` is a natural number, so `s' = |s|`. The branch `num1 = A + s'` equals `2 m r` only if `s = +s'`, i.e. only if `s ≥ 0`. If `s < 0`, then `2 m r = A + s = A − s'` is `num2`'s root, so the `h_num1`-based branch would be unsound. The check itself is symmetric (it tests both `num1` and `num2`), so the CHECK is complete for either sign; but the PROOF as written only identifies `r` with `num1/(2m)` and so needs `s ≥ 0` (the same missing fact as step 7). With `hs_nonneg` added, `↑(Nat.sqrt Δ.toNat) = s` (via `Nat.sqrt_eq'` on `Δ.toNat = (s.toNat)²`), and the `num1` branch is sound.
   The check also needs `Nat.Prime r.toNat ∧ Nat.Prime p.toNat` to be hypotheses `hr`, `hp`: they are (`simp [hpos, h_strip, hr, hp]`). The only strip solutions are `(m,d,r,p) = (2,2,6,4)` and `(4,8,49,41)`, excluded by `Nat.Prime r.toNat` false (r = 6, 49) — consistent with the `ok1` formula.
9. **`checkSmallRange_true : checkSmallRange = true := by decide` cannot work.** (a) plain `decide`: `maximum recursion depth has been reached` (run 46778501441). (b) `decide +kernel` (with `maxRecDepth 1000000`): `Tactic decide failed … did not reduce to isTrue or isFalse` (run 46782971136, job `check`). (c) Diagnostic (job `diag`, same run): even `Nat.sqrt 1000000 = 1000` by `decide +kernel` is *stuck* ("Reduction got stuck at the Decidable instance"), and so are Ben's checker restricted to m = 1, d = 1..10, `Nat.Prime 1000003`. Root cause: `Nat.sqrt` (and `Nat.Prime`'s `minFac`) are defined by well-founded recursion and do not reduce in the kernel/`decide`; and 202,140 iterations could not be done by `decide` anyway. A repair must replace `Nat.sqrt` by a structurally recursive (fuelled Newton) square root whose output is re-verified by a bracket `S² ≤ Δ < (S+1)²`, avoid `Nat.Prime` inside the checker, and split the range into chunked `decide +kernel` certificates. That is exactly what the green `main` of this repo does (`Regime2/CheckerDefs.lean`, `Regime2/Checker.lean`, `Regime2/Certs/M*.lean`; run 46764763350, only `[propext, Classical.choice, Quot.sound]`). It is NOT a minimal edit of Ben's file: his `checkSmallRange` definition itself must change.

## What the fixed branch shows (`ben-verbatim-t825u-fixed`)
Everything except the certificate is repaired with local edits (listed line by line in `BEN_T825U_FIXES.diff`): per-m case splits for the 8 `≠` goals, `omega` for `hp_pos`, sign of `linear_combination`, new facts `hd2`, `hsr`, `hs_nonneg`, `hQ_nonneg`, `↑(Nat.sqrt …) = s` via `Nat.sqrt_eq'`, a direct `all_goals first | …` instead of three bullets, `maxHeartbeats` raised on two declarations, and the certificate `checkSmallRange = true` turned into a hypothesis of `regime2_narrow_hensel_strip_empty_of_check`. `Core.lean` compiles green (run 46782971136 job `core`). The unconditional theorem with Ben's own `checkSmallRange` is NOT proved on that branch because of item 9.

## Scope reminder
The theorem has `h_strip : (r−p)² < 15p` as a hypothesis. It does not derive the strip bound and does not close the wide regime. No residual/paper/Zenodo change was made.
