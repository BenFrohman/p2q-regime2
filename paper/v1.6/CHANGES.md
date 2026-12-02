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
