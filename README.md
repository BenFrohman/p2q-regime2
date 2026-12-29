# p2q-regime2

[![Lean CI (build + axioms)](https://github.com/BenFrohman/p2q-regime2/actions/workflows/lean-ci.yml/badge.svg?branch=main)](https://github.com/BenFrohman/p2q-regime2/actions/workflows/lean-ci.yml) [![Regime2 CI (lake build, standard axioms)](https://github.com/BenFrohman/p2q-regime2/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/BenFrohman/p2q-regime2/actions/workflows/ci.yml) [![Lean header](https://github.com/BenFrohman/p2q-regime2/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/p2q-regime2/actions/workflows/lean-header.yml) [![PhiSigmaBox](https://github.com/BenFrohman/p2q-regime2/actions/workflows/phisigma.yml/badge.svg?branch=main)](https://github.com/BenFrohman/p2q-regime2/actions/workflows/phisigma.yml) [![P7Box](https://github.com/BenFrohman/p2q-regime2/actions/workflows/p7-box.yml/badge.svg?branch=main)](https://github.com/BenFrohman/p2q-regime2/actions/workflows/p7-box.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25746959.svg)](https://doi.org/10.5281/zenodo.25746959)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).

Related paper: *Further constraints on simultaneous totient and divisor-sum jumps of length 12: the form n = p²q*, concept DOI [10.5281/zenodo.22713135](https://doi.org/10.5281/zenodo.22713135) (all versions; see [p2q-jumps-lean](https://github.com/BenFrohman/p2q-jumps-lean)). This repository's residual-ledger paper is archived on Zenodo under that concept; the current version is **v1.6.5** (December 29, 2026), DOI [10.5281/zenodo.25746959](https://doi.org/10.5281/zenodo.25746959).

**CI.** `lean-ci.yml` checks that `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` are present and consistent and that every `.lean` file has the exact header, then runs `lake build` of every library (Mathlib from `lake exe cache get`), compiles other standalone checker files and lists by name any archived files outside the Lake build, and runs `Lean.collectAxioms` over every theorem (only `propext`, `Classical.choice`, `Quot.sound` allowed). The scan for `sorry`/`admit`/`native_decide`/`axiom` covers every `.lean` file and the full log. The log and axiom output are uploaded as the `lean-ci-certificate` artifact. The `PhiSigmaBox` Truth Gate (`PhiSigmaBox/Semantics.lean`, `truth-gate.lock.json`, `scripts/verify-lock.sh`, `.github/workflows/truth-gate.yml`, added in PR #29) locks `formal_claim` to an independent `paper_claim` transcribed from `paper/v1.6/residual_ledger_v16.tex`.

Lean 4 / Mathlib formalization of `Conjecture3.Regime2.regime2_narrow_hensel_strip_empty`
(Benjamin Stanley Frohman's statement, verbatim):

```lean
theorem regime2_narrow_hensel_strip_empty (p r : ℤ)
    (hp : Nat.Prime p.toNat) (hr : Nat.Prime r.toNat)
    (h_lower : p < r) (h_strip : (r - p) ^ 2 < 15 * p)
    (h_div : r ^ 2 ∣ L p) : False
```

with `L p = p^3 - p^2 - 12`.

- `Regime2/Basic.lean`: definitions `L`, `Q`, `Delta`, `Delta9`; Runge squeeze for `d ≥ 4493`.
- `Regime2/Checker.lean`: Boolean checker for `1 ≤ d ≤ 4492`, `1 ≤ m ≤ 44`, and its soundness proof.
- `Regime2/Certs*.lean`: certificates `checkRange m lo n = true` proved by `decide +kernel`.
- `Regime2/Main.lean`: the main theorem.
- `Axioms.lean`: `#print axioms` for the main theorem (built in CI).
- `gen_lean.py`: regenerates all Lean sources. `sim.py`: Python cross-check (evidence only).

Built only by GitHub Actions (`.github/workflows/lean-ci.yml` and the per-library workflows, e.g. `ci.yml`); the artifact `regime2-ci` holds the
build log, axioms output, scan result and manifest.


## ResidualArith (bound, not a closure)

Library `ResidualArith` (`docs/RESIDUAL_ARITH.md`; CI also in `.github/workflows/residual-arith.yml`) formalizes proved arithmetic pieces of the residual ledger. `ResidualArith/R2Bound.lean` adds the exact R2 identity for `N = r³ s`, the divisibility `r² ∣ L(p)`, and the bound `r² < p³` (for `p ≥ 5`, `r ≠ 0`). That bound is the integer form of `r < p^{3/2}` already used by the ledger to place R2 in the strip `p < r < p^{3/2}`. It is **not** a closure of residual R2. Wide R2 (the part of that strip outside the narrow Hensel window `(r-p)² < 15p`) remains open for `p > 10⁴` (it is kernel-checked empty for `5 ≤ p ≤ 10⁴`: `5 ≤ p ≤ 500` here, and the full range by `P2qJumps.Cert.strip_le_10000` in p2q-jumps-lean, `P2qJumps/Cert/Strip.lean`, main commit `39b693e`, CI run 47253708205; the Runge band `ResidualArith.wide_band_strip_empty` from PR #24 removes a further thin slice with `r > 10⁶` but does not close it), as does `ω(N) ≥ 4` in general. Box `(7,9)` is kernel-checked empty: `PhiSigmaBox.Real.B79.box_empty_7_9` in `PhiSigmaBox/Box79/Main.lean` (PR #20, merge commit `73b1b8d`, CI runs 47111117493 and 47187161004). Shape R3 (`N = r²st`) is recorded as closed on the ledger under the jump hypotheses by `P2qJumps.r2st_empty` / `N_ne_r2st` in p2q-jumps-lean (not proved in this repo). The σ elimination constant, when mentioned, is `p⁴ + p³ + p² - 12p - 12`. `ResidualArith/GeneralCeiling.lean` also has the shifted ceiling identity `A_p(p²q+12) = B_p((p²+p+1)(q+1)+12) + C_p(q-3p²)` with `A_p=3p⁴+3p³+4p²+p+13`, `B_p=3p⁴+12` (a pure polynomial identity over `ℤ`), the ceiling inequality for `p≥3` and `q≥3p²`, and the fact that the `p=7` case is three times the existing `(2816, 2405, 899)` identity. That is a ceiling inequality, not a residual closure.

## Citation

If you use this formalization or its paper, please cite it using [CITATION.cff](CITATION.cff). Version v1.6.5 (December 29, 2026) is archived on Zenodo at DOI [10.5281/zenodo.25746959](https://doi.org/10.5281/zenodo.25746959); all versions share the concept DOI [10.5281/zenodo.22713135](https://doi.org/10.5281/zenodo.22713135).

```bibtex
@software{frohman2026_p2q_regime2_v1_6_5,
  author    = {Frohman, Benjamin Stanley},
  title     = {p2q-regime2: Regime 2 narrow Hensel strip and p^2 q boxes (Lean 4 formalization)},
  version   = {1.6.5},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25746959},
  url       = {https://doi.org/10.5281/zenodo.25746959}
}
```
