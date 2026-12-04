# ResidualArith: proved arithmetic pieces of the p²q residual ledger

Library `ResidualArith` (CI: `.github/workflows/residual-arith.yml`). Pure arithmetic; no `BoxEmpty` claim.

| File | Theorems (all `ResidualArith.*`) |
|---|---|
| `GeneralCeiling.lean` | `ceiling_identity` (A(q₀)B(q) − B(q₀)A(q) = C_p (q − q₀)), `ceilC_pos` (C_p > 0 for p ≥ 3), `ceiling_le`, `ceilC_seven`, `p7_ceiling_specialization` (2816(49q+12) = 2405(57(q+1)+12) + 899(q−147)), `p7_specialization_from_general` Also `Ap`, `Bp` (coefficients `3p⁴+3p³+4p²+p+13` and `3p⁴+12`), `shift_ceiling_identity` (`A_p(p²q+12) = B_p((p²+p+1)(q+1)+12) + C_p(q-3p²)`, a polynomial identity over `ℤ`), `shift_ceiling_inequality` (ceiling inequality for `p≥3`, `q≥3p²`, using `C_p>0`; not a residual closure), `p7_shift_coefficients` / `p7_shift_is_triple` (`(A_7,B_7,C_7)=3·(2816,2405,899)`). |
| `EliminationInvariants.lean` | `elim_phi` ((p−1)N − pP = p³−p²−12), `elim_sigma` (p²S − (p²+p+1)N = p⁴+p³+p²−12p−12), `elim_sigma_seven` (49S − 57N = 2697), `three_dvd_S_seven` (3 ∣ S), `seven_not_dvd_N`; `stated_elim1_ne`, `stated_elim2_ne` record that the constants `p²−13p−12` and `p⁴+p³+13p²−12p−12` quoted in the task summary are not the values of these expressions |
| `TelescopingCutoff.lean` | `tail_ceiling`, `no_hit_of_ceiling`, `no_hit_k6` (all factors ≥ 41), `no_hit_k7` (≥ 47), `no_hit_k8` (≥ 53) for the square-free p = 7 model 49∏(x+1) = 57∏x + 2697; `threshold_k6/7/8` (numeric thresholds 40/46/53) |
| `HenselNarrow.lean` | `disc_L` (Δ = −3936), `factor_3936`, `bezout_L`, `repeated_root_dvd`, `prime_dvd_3936`, `root_simple`, `L_taylor`, `hensel_unique`, `hensel_exists`, `sq_root_determined_mod_r`, `L41_sq_residues` (`decide +kernel`), `L41_sq_dvd_iff` (41² ∣ L(p) ↔ p ≡ 1257 mod 1681), `L_mod41_factor`, `double_root_28_no_lift`, `no_p_below_41`, `narrow_strip_r41_empty` |
| `R2Bound.lean` | `L_pos_iff` (0 < L(p) iff 3 ≤ p), `L_lt_cube`, `Lnat`, `r2_dvd_L` (the R2 equations force r² ∣ L(p)), `r2_sq_le_L_lt_cube` / `r2_sq_le_Lnat_lt_cube` (if 3 ≤ p and r² ∣ L(p) then r² ≤ L(p) < p³, hence r² < p³), `r2_closes_ge_three_halves` / `_nat` / `_real` (divisibility closes r ≥ p^{3/2}), `r2_form_sq_lt_cube`, `L_seven`, `L_seven_lt_19_sq` (L(7)=282 < 19²=361) |
| `R2StripData.lean` | `L_facts_500`: certified factorizations of Lnat p for every prime 5 ≤ p ≤ 500 |
| `R2StripCheck.lean` | `factsOf_mem` (those factorizations are complete and consist of primes), `r2_hits_p_le_500` (the only prime pairs with 5 ≤ p ≤ 500, 5 ≤ r, r ≠ p and r² ∣ Lnat p are (41,7), (139,7) and (433,7)), `r2_hit_quotients` (L/r² = 1372, 54414, 1652964), `r2_strip_empty_p_le_500` (no prime r with p < r, r² < p³ and r² ∣ Lnat p, for 5 ≤ p ≤ 500), `r2_dvd_le_500_implies_r_lt_p` (combined with the bound: every such r ≠ p has r < p) |
| `WideBand.lean` | `runge_identity` ((27y)² = B² − E for y² = Δ_m(d)), `squeeze_large_m` (m ≥ 3, 2m³ < d), `squeeze_small_m` (m ∈ {1,2}, d ≥ 578), `wide_band_strip_empty` / `_nat` (no integers 0 < p < r with 10⁶ < r, 2(3d²+2d)³ ≤ d r³ for d = r − p, and r² ∣ L(p); the band bound is a hypothesis). The band reaches into the wide strip only for r ≳ 2.2·10⁹. This does not close wide R2, which stays open. |

The probe `scripts/r2_strip_probe.py` (log `docs/r2_strip_probe_p500.log`) independently reproduces the same three pairs; it is a computation, not the certificate. The certificate is the Lean theorems above, proved with `interval_cases` and `norm_num` (no `native_decide`).
| `R2Bound.lean` (bound-form corollaries) | `L_pos` (p ≥ 5), `r2_k_ge_one`, `r2_sq_lt_cube` (r² < p³ for p ≥ 5, r ≠ 0, r²k = L(p)) are kept under their earlier names, now stated after and derived from the sharper `L_pos_of_ge_three` / `L_lt_cube` above; `r2_exact_identity` and `elim_phi_L` are as in the first row. Nothing was weakened. Divisibility closes r ≥ p^{3/2}; the strip p < r < p^{3/2} is shown empty for p ≤ 500 only. Wide R2 (primes r with p < r < p^{3/2}, r² | L(p), (r−p)² ≥ 15p) is empty for 5 ≤ p ≤ 500 and open for p > 500. |

Not here: the search "no primes 5 ≤ p < r ≤ 10⁶ with r² ∣ L(p)" is the kernel theorem
`hensel_r_le_1e6` in `BenFrohman/p2q-jumps-lean` (`P2qJumps/Hensel.lean`). This repository does not prove that bound. The boxes are in
`PhiSigmaBox/RealBoxMain.lean` (`BoxEmpty 7 6/7/8`, `71 6/7`); `BoxEmpty 7 9` is kernel-checked empty by `PhiSigmaBox.Real.B79.box_empty_7_9` in `PhiSigmaBox/Box79/Main.lean` (PR #20, merge commit 73b1b8d, CI runs 47111117493 and 47187161004).

Closed by divisibility, for every integer p ≥ 3: the region r ≥ p^{3/2} with r² ∣ L(p). Empty and kernel-checked in this library, for primes 5 ≤ p ≤ 500 only: the strip p < r < p^{3/2} with r² ∣ L(p). The same strip stays open for p > 500.

Residual remains open: the R2 strip p < r < p^{3/2} for p > 500 (Hypothesis R2 in full is therefore still open) and
ω(N) ≥ 4 in general. Box (7,9) is closed (kernel-checked empty, see above). (Shape R3, N = r²st, is closed under the jump hypotheses by `P2qJumps.r2st_empty` / `N_ne_r2st` in `p2q-jumps-lean`, main 47071f1, CI run 47025357268; not proved in this repo.)
