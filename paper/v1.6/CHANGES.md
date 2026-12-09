## Update, 3 December 2026 (supersedes the older lines below that say nothing proves `BoxEmpty 7 6/7/8`)

- `BoxEmpty p k` has no square-free conjunct (PR #12, commit e3d4847). `PhiSigmaBox.Real.box_empty_7_6`, `box_empty_7_7`, `box_empty_7_8`, `box_empty_71_6`, `box_empty_71_7` prove it for all `N`, kernel-checked with `decide +kernel`, axioms `propext`, `Classical.choice`, `Quot.sound` (main CI run 47035788547).
- `PhiSigmaBox/P7Box.lean` now proves `PhiSigmaBox.P7.box_empty_7_6/7/8 : BoxEmpty 7 k` by deriving them from the `Real` theorems, and keeps its original square-free search as `BoxEmptySqfree` / `box_empty_sqfree_7_6/7/8`. Nothing is weakened.
- Box `(7,9)` is open. The overall residual (wide Hypothesis R2, `omega(N) >= 4` in general) stays open.
- R3 split (GA-53): shape `N = r^2 s t` (distinct primes) is closed under the jump hypotheses by `P2qJumps.r2st_empty` / `P2qJumps.N_ne_r2st` in `BenFrohman/p2q-jumps-lean` (main 47071f1, kernel-certificate run 47025357268, axioms propext/Quot.sound/Classical.choice, no sorryAx). Those lemmas are not in this repository. `omega(N) >= 4` is its own open line.

# v1.6 paper section (Regime 2) and residual ledger

Files: `regime2_section.tex`, `residual_ledger_v16.tex`, `standalone_v16.tex` (build wrapper).

Changes relative to the earlier v1.6 draft (`ben_t783u_v16_section.tex`):

- Theorem `thm:regime2-empty` is now stated as conditional on the narrow-strip hypothesis
  `(r - p)^2 < 15p`. The claim that Regime 2 is "unconditionally empty" is removed.
  The jump equations for `N = r^3 V` force `r^2 | L(p)` and `r > p`; the strip bound is a hypothesis, not derived.
- Runge proof kept. The bound on `m` is now `1 <= m <= 44` (from `3d^2 + 2d < 45r`), which removes
  the case split on `r`; the finite check is over `44 x 4492 = 197,648` pairs. Survivors `(m, d, r, p) = (2, 2, 6, 4)` and `(4, 8, 49, 41)` are excluded (6 and 49 composite).
- The sentence "formally verified in Lean 4" is replaced by an exact CI reference: kernel-checked in private CI run 46764763350 (commit 377282b), standard axioms only. (Earlier drafts of this section said kernel verification pending; that was before the run finished.)
- New remark: asymptotic balance of the coupled phi(V)/sigma(V) equations, labelled heuristic and reported by the author, not proved.
- Master theorem replaced by a residual ledger: six boxes, weak 2-adic cores, and the wide cubic regime (open). Author's sweeps for (7,6), (7,7) and (7,8) (4,548,918 prefixes, 0 hits, max r-bound 1871291, 0 incomplete, 0 singular, 3413 s) are recorded as computationally exhausted, evidence only; the boxes stay in the residual until a Lean certificate is kernel-checked. Part II stays conditional on Hypothesis H / Hardy-Littlewood; Granville/abc does not close the strip. No Clay or full-resolution claim.

## Update after audit of the t823u materials

- Added Proposition `prop:r3V-symmetric-balance` with the exact cleared-denominator identities (Lean: `SymmetricBalance/Identities.lean`, branch `lean-symmetric-balance`; kernel-checked in private CI run 46765339717, standard axioms only) and expansions labelled as not formalized. The earlier `e_1/V ≈ 1/(2p^2)` and `(2δ+1)/(2p^2)` balances are replaced: the exact identity gives `e_2/V = δ/p^2 + O((δ^2+1)/p^3)` and `e_1/V = O(1/p^3 + δ^2/p^4)`.
- Removed the "positive real hierarchy" consistency claim (it conflicts with the exact `e_1` balance for `δ ≪ p`).
- Removed the corollary on `∑ 1/w < √15 p^{-3/2}` and the phrase "verified in Lean 4" / "unconditionally closed".
- Added Corollary: an `r^3 V` counterexample lies in the wide regime `(r-p)^2 ≥ 15p`.
- `(71,6)`: reported by the author, no statistics supplied; not recorded as evidence.

- Lean status remark now reads: kernel-checked in Lean 4 (commit 377282b, CI run 46764763350, standard axioms only), under the strip hypothesis `(r-p)^2 < 15p`; the equivalence with `0 < r-p < sqrt(15p)` is not Lean-locked.

## t824u box table

- Added Table `tab:box-verification` with the author's prefix-sweep counts (numbers verbatim). Caption kept, with the addition `(author's computation; not kernel-checked)`.
- Surrounding text states that the sweeps are evidence only; Lean reflection certificates are pending; the boxes stay in the formal residual.
- Ledger update: $(7,6)$, $(7,7)$, $(7,8)$ and $(71,6)$ computationally exhausted (author's sweeps; evidence only); $(7,9)$ pending; $(71,7)$ open; wide cubic regime open; residual open. Removed the earlier note that statistics for $(71,6)$ were not supplied.

## t826u / t827u audit rewrite

- Hypothesis R2 is stated as open, with the strip `p < r < p^{3/2}` and `r^2 | L(p)` as in the notes of `p2q-jumps-lean`. There is no theorem `regime2_narrow_hensel_strip_empty` in that repository, and `(r-p)^2 < 15p` is not the hypothesis used there.
- The former Theorem 1 is recast as a Lemma in the repository `p2q-regime2` only: a conditional emptiness result for the narrower subcase `(r-p)^2 < 15p`. It is not presented as a theorem of `p2q-jumps-lean` and does not close R2.
- A three-way separation is added: kernel-checked statements (with repo, commit, CI run and axioms); definitions only (`BoxEmpty 7 6`, `BoxEmpty 7 7`); and computational evidence.
- (7,6) and (7,7) are computationally empty under the φ/σ equations (`q ≥ 147`; incomplete=0, hits=0, singular=0), as computational entries only. Lean certificates have not been written. A `decide` certificate for (7,6) would require the abundancy ceiling, the φ lower bound and `v_cutoff` to be Lean theorems first.
- (7,8) is open and still running (after 1h20m): finished r1=11 (1,379,717) and r1=13 (1,980,450) with hits=0 and incomplete=0; has not printed r1=17 yet. Not an empty box. The earlier 4,548,918 "exhausted" row is superseded and removed as a closure.
- (7,9) is not started. 646 depth-4 prefixes lack an ordinary ratio ceiling or are past the sieve; the separate ceiling proof is at 25 of 646 (running max ceiling 1,798). Until that file closes, (7,9) does not have a proved finite cutoff on every branch.
- (71,7) is running in three parts, each past 705,691,648 solved prefixes, with hits=0 and incomplete=0 on the progress lines. Open.
- (71,6): the earlier author report is kept as author-reported evidence only and is marked as not reconfirmed in the live 6:24 PM CT status (Ben did not restate it in t827u).
- Closed forms in `PhiSigmaBox/Certificate.lean` are named as the author listed them: `sumFrom`, `geSum`, `sigma_p2q`, `phi_rhs_gap`. `phiForm` is not identified with Euler's totient. A remark records that the `phisigma-box` branch currently uses different identifiers.
- The Cauchy bound applies only at depth k-3 to one fixed prefix and does not by itself close the full tree for higher k.
- No box is marked closed until its run finishes with incomplete=0 and a Lean certificate is kernel-checked. The residual remains open.

## t828u lock (6:27 PM CT)

- Locked the computational ledger to the author's confirmed wording.
- (7,6) and (7,7) are computationally empty under the corrected φ/σ equations (entries only, not kernel proofs): (7,6) 6871 prefixes, max r=576; (7,7) 170347 prefixes, max r=18210; both incomplete=0, singular=0, hits=0.
- (7,8): finished r1=11 and r1=13 (incomplete=0); has not reached r1=17. Not empty until the process terminates with a final incomplete=0 line. The earlier 4,548,918 row is replaced.
- (7,9): not started. Separate ceiling argument covering 646 depth-4 prefixes is only at 25 of 646. A finite cutoff does not yet exist on every branch.
- (71,7): three parts each past 7.05×10^8 solved prefixes, hits=0 and incomplete=0 on progress lines. Remains open until those runs complete.
- (71,6) was not listed in this confirmation: kept as author-reported evidence only, not reconfirmed, and not among the closed entries.
- The Cauchy bound is a per-prefix termination certificate only. No unfinished box is marked closed. The residual remains open.

## t829u PhiSigmaBox names

- The ledger now uses the exact names from the author's `PhiSigmaBox/Certificate.lean` (namespace `PhiSigmaBox`): `sigma` (defined as `sumFrom n 1 n`), `sigmaForm`, `phiForm`, `sigma_p2q`, `phi_rhs_gap`, `sigma_rhs_gap`, `gap_at_p_71`, `dvd_p2_mul_q_iff`, `IsSix`, `geSum`, `scan`, `sumFrom_eq_scan`, `six_distinct`, `six_sum_form`, `IsPhiSigmaHit`, and `BoxEmpty`.
- `IsPhiSigmaHit` multiplies `phiForm p q + 12` and `sigma (p^2 q) + 12` and does not call Euler's totient. `phiForm` is not identified with `Nat.totient`.
- `BoxEmpty` is a definition. Nothing proves `BoxEmpty 7 6` or `BoxEmpty 7 7`.
- The earlier remark about `sumDivFrom` / `totient_eq` on branch `phisigma-box` is removed. The file containing the author's names was not found in this repository, in `p2q-jumps-lean`, or on the box; the ledger notes: names as in the author's `PhiSigmaBox/Certificate.lean`; file not yet in this repository.
- The residual remains open.

## t830u (7,8) final log

- (7,8) is now computationally empty under the corrected φ/σ equations, as a computational entry only. Final log: time=4492.376s, checked=4548918, hits=0, max_r_bound=1871291, incomplete=0, singular=0. `BoxEmpty 7 8` remains a definition; nothing proves it.
- The residual remains open for (7,9) and (71,7), and for Hypothesis R2 and the weak 2-adic cores.

## t831u classical totient bounds

- Recorded that the classical bounds on Euler's totient (Rosser--Schoenfeld 1962, Nicolas-type bounds, and the relation to σ) are, per the author, sufficient for the finite-cutoff arguments in the Python certificate. They are cited classical results, not Lean theorems, and they do not close the open residual cases. No page-level bibliographic details are given (none were already in the bibliography).
- The residual remains open for (7,9) and (71,7).

## Update, 3 December 2026 (ledger repair after #19)

- Wide R2 is now defined exactly: the primes `r` with `p < r < p^{3/2}`, `r² | L(p)` and `(r−p)² ≥ 15p`, i.e. the part of the strip not covered by the narrow case `(r−p)² < 15p`. `r ≥ p^{3/2}` is not wide R2; it is closed by divisibility (`r² ≤ L(p) < p³`). Wide R2 is empty for `5 ≤ p ≤ 500` and open for `p > 500`.
- Box `(7,9)`: `PhiSigmaBox.Real.B79.box_empty_7_9` (PR #20, 73b1b8d; runs 47111117493, 47187161004). All six boxes are kernel-checked empty.
- R3 statements quoted verbatim; stale "Certificate.lean is not yet in this repository" removed.
- The residual remains open: wide R2 for `p > 500`, and `omega(N) >= 4` in general.

- Ledger table: added the row for `ResidualArith/R2WideClosure.lean` (PR #27, commit d5e233d, ResidualArith CI run 48280494909), with the terminology note that its "Wide R2" is the range r >= p^{3/2}, not the ledger's wide R2 strip.

- Lean CI: added a leanchecker / lean4checker replay of every built module (one module per run, modeled on p2q-jumps-lean kernel-certificate.yml); any failure or a replay-count mismatch fails the job.
- Ledger wording: "This draft does not identify phiForm ..." now reads "This paper ...". Kernel-checked ranges stated by repository: 5 <= p <= 500 in p2q-regime2; 5 <= p <= 10^4 in p2q-jumps-lean (strip_le_10000, run 47253708205).
- ResidualArith/R2WideClosure.lean: theorem wide_r2_unconditionally_empty renamed r_ge_three_halves_unconditionally_empty and its docstring no longer calls r >= p^{3/2} "Wide R2" (names only; statements unchanged).
