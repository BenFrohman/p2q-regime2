# Truth Gate (Semantics Lock)

The Truth Gate is the highest and final gate for `PhiSigmaBox` in this repository. Only true,
honestly proved theorems pass it.

## The vacuity trap

A paper's claim is written in English, so Lean can only check `formal_claim ↔ paper_claim` once
`paper_claim` is itself written in Lean. If `paper_claim` is defined to be `formal_claim`, or
merely unfolds to it or aliases it, then `intended_correspondence` is just `Iff.rfl`. That is
forbidden.

## What is locked here

- `PhiSigmaBox/Semantics.lean` holds `formal_claim : Prop` and an independent literal
  transcription `paper_claim : Prop` written directly from `paper/v1.6/residual_ledger_v16.tex`
  using `Nat.divisors`, `Nat.totient`, and `Nat.primeFactors` without referencing
  `formal_claim`, `BoxEmpty`, or `Jumps`.
- `theorem intended_correspondence : formal_claim ↔ paper_claim` is proved with real reasoning
  (never `Iff.rfl` or `rfl`), using only `propext`, `Classical.choice`, and `Quot.sound`.
- `theorem paper_claim_holds : paper_claim` is obtained explicitly as
  `intended_correspondence.mp formal_claim_holds`.
- `truth-gate.lock.json` pins the SHA-256 hashes of `paper/v1.6/residual_ledger_v16.tex` and each
  locked Lean declaration, together with the pinned Lean toolchain (`leanprover/lean4:v4.26.0`).
- `scripts/verify-lock.sh` and `.github/workflows/truth-gate.yml` verify the lock, build
  `PhiSigmaBox.Semantics`, audit `#print axioms`, and fail on any forbidden token or hash drift.
