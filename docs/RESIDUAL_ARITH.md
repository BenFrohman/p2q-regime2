# ResidualArith: proved arithmetic pieces of the p²q residual ledger

Library `ResidualArith` (CI: `.github/workflows/residual-arith.yml`). Pure arithmetic; no `BoxEmpty` claim.

| File | Theorems (all `ResidualArith.*`) |
|---|---|
| `GeneralCeiling.lean` | `ceiling_identity` (A(q₀)B(q) − B(q₀)A(q) = C_p (q − q₀)), `ceilC_pos` (C_p > 0 for p ≥ 3), `ceiling_le`, `ceilC_seven`, `p7_ceiling_specialization` (2816(49q+12) = 2405(57(q+1)+12) + 899(q−147)), `p7_specialization_from_general` Also `Ap`, `Bp` (coefficients `3p⁴+3p³+4p²+p+13` and `3p⁴+12`), `shift_ceiling_identity` (`A_p(p²q+12) = B_p((p²+p+1)(q+1)+12) + C_p(q-3p²)`, a polynomial identity over `ℤ`), `shift_ceiling_inequality` (ceiling inequality for `p≥3`, `q≥3p²`, using `C_p>0`; not a residual closure), `p7_shift_coefficients` / `p7_shift_is_triple` (`(A_7,B_7,C_7)=3·(2816,2405,899)`). |
| `EliminationInvariants.lean` | `elim_phi` ((p−1)N − pP = p³−p²−12), `elim_sigma` (p²S − (p²+p+1)N = p⁴+p³+p²−12p−12), `elim_sigma_seven` (49S − 57N = 2697), `three_dvd_S_seven` (3 ∣ S), `seven_not_dvd_N`; `stated_elim1_ne`, `stated_elim2_ne` record that the constants `p²−13p−12` and `p⁴+p³+13p²−12p−12` quoted in the task summary are not the values of these expressions |
| `TelescopingCutoff.lean` | `tail_ceiling`, `no_hit_of_ceiling`, `no_hit_k6` (all factors ≥ 41), `no_hit_k7` (≥ 47), `no_hit_k8` (≥ 53) for the square-free p = 7 model 49∏(x+1) = 57∏x + 2697; `threshold_k6/7/8` (numeric thresholds 40/46/53) |
| `HenselNarrow.lean` | `disc_L` (Δ = −3936), `factor_3936`, `bezout_L`, `repeated_root_dvd`, `prime_dvd_3936`, `root_simple`, `L_taylor`, `hensel_unique`, `hensel_exists`, `sq_root_determined_mod_r`, `L41_sq_residues` (`decide +kernel`), `L41_sq_dvd_iff` (41² ∣ L(p) ↔ p ≡ 1257 mod 1681), `L_mod41_factor`, `double_root_28_no_lift`, `no_p_below_41`, `narrow_strip_r41_empty` |
| `R2Bound.lean` | `L_pos`, `L_lt_cube`, `r2_exact_identity`, `elim_phi_L` ((p−1)(p²q+12) − p(p(p−1)(q−1)+12) = L(p)), `r2_dvd_L` (r² ∣ L(p)), `r2_k_ge_one` (k ≥ 1 from L(p) > 0), `r2_sq_lt_cube` (r² < p³). This is a **bound**, not a closure: R2 solutions satisfy r < p^{3/2}, which the ledger already uses. Wide R2 (the strip outside the narrow window (r−p)² < 15p) remains open. The σ constant, if mentioned, is p⁴+p³+p²−12p−12. |

Not here: the search "no primes 5 ≤ p < r ≤ 10⁶ with r² ∣ L(p)" is the kernel theorem
`hensel_r_le_1e6` in `BenFrohman/p2q-jumps-lean` (`P2qJumps/Hensel.lean`). The boxes are in
`PhiSigmaBox/RealBoxMain.lean` (`BoxEmpty 7 6/7/8`, `71 6/7`); `BoxEmpty 7 9` is open.

Residual remains open: box (7,9) (partial), wide R2 (r > 10⁶ or outside the narrow strip),
ω(N) ≥ 4 in general. (Shape R3, N = r²st, is closed under the jump hypotheses by `P2qJumps.r2st_empty` / `N_ne_r2st` in `p2q-jumps-lean`, main 47071f1, CI run 47025357268; not proved in this repo.)
