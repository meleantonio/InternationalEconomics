# Source map

Arkolakis, C., Costinot, A., & Rodríguez-Clare, A. (2012), “New Trade Models,
Same Old Gains?”, *American Economic Review* 102(1): 94–130,
[DOI 10.1257/aer.102.1.94](https://doi.org/10.1257/aer.102.1.94).

**Numbering.** All internal equation, appendix and page references, including
(9)–(12), (A10), (A13)–(A14) and Appendix A1, follow the
[MIT DSpace post-peer-review manuscript](http://hdl.handle.net/1721.1/61737)
dated 29 Dec 2010. This numbering **has not been verified** against the
published AER print version (pp. 94–130).

Names are relative to `ArkolakisCostinotRodriguezClare2012`. In each table
the stated namespace applies to unqualified Lean names. **Complete** means
the claim is proved under the hypotheses in that row. **Partial** identifies
where the macro argument takes a differential relation as input or depends
on that input. See [explicit hypotheses and scope](corrections.md) for the
distinction between the macro and structural results.

## Appendix A1, Lemma 1 and the macro route

In `Model.lean` and `Proposition1.lean`, use the namespace `MacroPath`.
The first index denotes the exporter. The destination `j` is fixed.

| Manuscript | Claim or input | Lean | Status |
| --- | --- | --- | --- |
| Appendix A1, Steps 1–3 | Real income is positive and equals nominal income divided by the price index | `W`, `W_pos` | Complete |
| Appendix A1, Steps 1–3 | Fixed domestic cost and nominal income have zero derivatives | `c_domestic`, `c'_domestic`, `Y_const`, `hasDeriv_Y` | Complete |
| Appendix A1, Steps 1–3 | Shares sum to one, hence their derivatives sum to zero | `sum_lam`, `sum_lam'` | Complete |
| Lemma 1, (A10) | The share-weighted cost change equals the log price change | `envelope` | Partial, assumed at the macro level |
| R3, (A13) | Relative import demand responds to relative delivered costs with elasticity `ε` (R3 simplification of (A13)) | `ces`, `hasDeriv_log_lam` | Partial, assumed in differential form |
| Appendix A1, (A14) | Price-index response `P′/P = −(1/ε) λ′ⱼⱼ/λⱼⱼ` derived from (A10) and R3/(A13) | `price_ratio`, `hasDeriv_log_P` | Complete given (i)–(ii) |
| Appendix A1, Step 4 | Weight the relative equations by shares and sum to eliminate foreign share derivatives | `weighted_ces` | Complete given R3 |
| Appendix A1, Step 4 | `P′/P = −(1/ε) λ′ⱼⱼ/λⱼⱼ` and the log welfare derivative has the opposite sign | `price_ratio`, `hasDeriv_log_P`, `hasDeriv_log_W` | Complete given (i)–(ii) |
| Appendix A1, Step 5 | `log W − (1/ε) log λⱼⱼ` is constant on the closed interval | `log_W_invariant` | Complete given (i)–(ii) |
| Proposition 1, (9) | Log and power forms of the endpoint welfare ratio | `proposition1_log`, `proposition1` | Partial relative to the general microeconomic derivation of Lemma 1 |
| Corollary 1, (10) | A unit terminal domestic share gives `W₁/W₀ = λ₀^(−1/ε)` | `corollary1` | Partial on the same basis, conditional on the endpoint |
| Boundary of (10) | With another supplier the home share stays below one. The welfare ratio converges as that share tends to one | `domestic_lt_one`, `tendsto_autarky` | Complete given the path hypotheses and share convergence |

The following consequences of (10) are in the **root namespace**.

| Manuscript | Claim | Lean | Status |
| --- | --- | --- | --- |
| (10) | Fraction of real income lost in autarky | `GFT` | Complete |
| (10), bounds | Strictly between zero and one for an interior domestic share, zero at one | `GFT_mem_Ioo`, `GFT_one` | Complete |
| (10), domestic share | Strictly decreasing on `(0, 1]` for fixed negative elasticity | `GFT_strictAntiOn_share` | Complete |
| (10), elasticity | Strictly increasing in the reciprocal absolute elasticity, equivalently in signed `ε < 0`, for interior `0 < λ < 1` (at `λ = 1`, gains are identically `0`) | `GFT_lt_of_inv_abs_lt`, `GFT_strictMonoOn_elasticity` | Complete |

## Structural CES-Armington instance

Use `StructuralEconomy` for the state variables in `Model.lean` and the
state-level results in `StructuralGravity.lean`.

| Manuscript | Claim | Lean | Status |
| --- | --- | --- | --- |
| R3′ | Bilateral term `Aᵢⱼ = Nᵢ χᵢⱼ (wᵢ τᵢⱼ)^ε` and its sum over exporters | `A`, `A_pos`, `Φ`, `Φ_pos` | Complete |
| R3′ | Positive normalised bilateral shares `λᵢⱼ = Aᵢⱼ / Φⱼ` | `lam`, `lam_pos`, `sum_lam`, `domestic_lt_one` | Complete |
| CES prices and income | `Pⱼ = Φⱼ^(1/ε)` and `Yⱼ = wⱼ Lⱼ` | `P`, `P_pos`, `Y`, `Y_pos` | Complete |
| Welfare | Aggregate real income and the real wage are positive | `W`, `W_pos`, `realWage`, `realWage_pos` | Complete |
| Corollary 1, (10) | Restrict consumption to domestic supply and compute the exact real-income loss | `autarkyWelfare`, `autarky_ratio`, `gains_from_trade` | Complete |

For the C¹ construction in `StructuralGravity.lean`, use `StructuralPath`.
No price or share derivative is assumed in this structure.

| Manuscript | Claim | Lean | Status |
| --- | --- | --- | --- |
| Appendix A1, Steps 1–3 | Wage and trade-cost paths generate the state, positive costs and their derivatives | `state`, `c`, `c_pos`, `c'`, `hasDeriv_c`, `continuous_c'` | Complete |
| R3′ | Bilateral terms grow at `ε` times the cost growth rate | `A_eq`, `costGrowth`, `continuous_costGrowth`, `hasDeriv_A` | Complete |
| R3′ | Differentiate the CES sum and form its log derivative | `Φ'`, `hasDeriv_Φ`, `ΦGrowth`, `continuous_ΦGrowth` | Complete |
| (A10), hypothesis (i) | Differentiate the price index and derive the share-weighted envelope | `P'`, `hasDeriv_P`, `continuous_P'`, `envelope` | Complete |
| R3′, shares | Differentiate normalised expenditure shares | `lam'`, `hasDeriv_lam`, `continuous_lam'` | Complete |
| R3, (A13), hypothesis (ii) | Subtraction cancels the common log derivative of `Φ`, yielding the R3 simplification of (A13) | `ces` | Complete |
| Appendix A1 and (9) | Construct the macro path and apply its welfare theorem | `toMacroPath`, `proposition1` | Complete |

## Finite shocks and Proposition 2

In `StructuralGravity.lean`, `StructuralEconomy.SameFundamentals` fixes
`ε, χ, N, L` across the two states. The definitions `wHat`, `tauHat`,
`lamHat`, `PHat`, `WHat` and `BalancedTrade` are in `StructuralEconomy`.
The theorems below are in `StructuralEconomy.SameFundamentals`. Here
`Dⱼ = ∑ₖ λₖⱼ (ŵₖ τ̂ₖⱼ)^ε` abbreviates the sum in the Lean statements.

| Manuscript | Claim | Lean | Status |
| --- | --- | --- | --- |
| (11), numerator | The ratio of bilateral terms equals `(ŵᵢ τ̂ᵢⱼ)^ε` | `A_ratio` | Complete |
| (11), denominator | `Φ′ⱼ / Φⱼ = Dⱼ` | `Φ_ratio` | Complete |
| Appendix B, (B3) | Bilateral share ratio `λ̂ᵢⱼ = (ŵᵢ τ̂ᵢⱼ)^ε / Dⱼ` and the corresponding counterfactual level | `lamHat_eq`, `lam_eq` | Complete |
| Proposition 2, (11) | General domestic ratio and its reduction to `1 / Dⱼ` for unit domestic hats (`domestic_lamHat_of_fixed` is (11)) | `domestic_lamHat`, `domestic_lamHat_of_fixed` | Complete |
| (11), price response | `P̂ⱼ = Dⱼ^(1/ε)` | `PHat_eq` | Complete |
| (9), (12), income | `Y′ⱼ = ŵⱼ Yⱼ` and `Ŵⱼ = ŵⱼ / P̂ⱼ` | `Y_eq`, `WHat_eq` | Complete |
| Proposition 1, (9) | The finite-shock welfare formula with fixed domestic trade cost | `proposition1` | Complete |
| Corollary 1, (10) | Unit counterfactual home share with fixed domestic trade cost | `corollary1` | Complete, conditional on that share |
| Proposition 2, (12) | Counterfactual trade balance with income changes expressed in wage hats | `wage_eq` | Complete |
| Proposition 2, (B5) / (12) | Substitute (B3) into trade balance to give (B5) in baseline data and hats (equivalent to (12) since `Yᵢ > 0`) | `wage_eq_hats` | Complete |
