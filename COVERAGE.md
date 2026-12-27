# Coverage

This file lists every numbered result of the [paper](paper/robust-multi-unit-auctions.pdf), then the claims in the text without a number, with the Lean declarations that prove them. All names live in the namespace `RMUA`. "Proved" means that the declarations compile without `sorry` or project axioms and that no paper-specific hypothesis is left undischarged. [CORRESPONDENCE.md](CORRESPONDENCE.md) explains the definitions, translates the notation and lists the differences in formulation.

## Numbered results

| Number | Result | Lean declarations | Status |
| --- | --- | --- | --- |
| Definition 1 | Vickrey and pooling auctions, critical payments, truthfulness | `vickWins`, `poolWins`, `critPay`, `critMech`, `lotteryAuction`, `lotteryAuction_truthful`, `vick_critPrice`, `pool_critPrice` | Proved |
| Example 1, with Figure 1 | The price of a lottery | `example1` | Proved |
| Definition 2 | Standard mechanisms | `Mechanism.IsStandard`, `standard` | Proved |
| Theorem 1 | Optimal auction, three regimes, unique worst case | `aLow_spec`, `aHigh_spec`, `aLow_lt_aHigh`, `exists_formatRule`, `theorem1`, `theorem1_formats` | Proved |
| Proposition 1 | Positive dependence: exchangeable and affiliated, or i.i.d. conditional on a common state | `proposition1`, `proposition1_ratio`, `proposition1_reserve`, `dependence_needed` | Proved |
| Proposition 2 | Demand for several units: saddle point, formats, comparison of cutoffs and the exceptional case | `Dem.proposition2`, `Dem.proposition2_law`, `Dem.proposition2_lottery`, `Dem.proposition2_formats`, `Dem.proposition2_cutoffs`, `Dem.aHigh_eq_one` | Proved |
| Proposition 3 | Supply and competition: the minimax regret, also at `k=n`, and the cutoffs | `proposition3_i`, `proposition3_ii`, `prop3_k`, `prop3_n`, `prop3_lam` | Proved |
| Lemma 1 | Revenue bound and benchmark | `Mechanism.lemma1_revenue_bound`, `Bench_erLaw` | Proved |
| Lemma 2 | The functions `HV` and `HP` | `HV_strictAntiOn`, `HP_strictAntiOn`, `HV_lt_HP`, `tendsto_HV_zero`, `tendsto_HP_zero`, `tendsto_HV_one`, `tendsto_HP_one` | Proved |
| Lemma 3 | Loss at each price level | `Lottery.HasDensities.layers`, `hasDerivAt_ell`, `slope_strictAntiOn`, `ell_lt_of_slope_zero` | Proved |
| Theorem 2 | Service and unsold units at every optimum, standard gap | `theorem2_printed`, `theorem2`, `slacks`, `theorem2_standard`, `theorem2_standard_uniform` | Proved |
| Corollary 1 | Mandatory sale | `corollary1` | Proved |
| Theorem 3 | Optimal fixed reserve | `theorem3_printed`, `theorem3` | Proved |
| Theorem 4 | Optimal random reserve | `theorem4_printed`, `theorem4`, `mid_root`, `VR_low`, `VR_high`, `random_reserve_statics`, `aZero_order` | Proved |
| Theorem 5 | Standard mechanisms and common reserves | `theorem5_printed`, `theorem5`, `aS_order` | Proved |
| Lemma 4 | Lower bound for standard mechanisms, in words and as the formula (D-2) of Appendix D.3 | `lemma4_printed`, `acceptAuction`, `lemma4`, `lemma4_bound_eq` | Proved |
| Proposition 4 | No saddle point | `proposition4`, `no_saddle_point`, `known_law_better` | Proved |
| Theorem 6 | Optimal ratio | `theorem6_printed`, `theorem6`, `tauCut_spec` | Proved |
| Proposition 5 | Supply and competition under the ratio, also at `k=n` for the ratio | `proposition5_i`, `proposition5_ii` | Proved |
| Proposition 6 | When no reserve is best | `proposition6` | Proved |
| Proposition 7 | Large markets: the common limit for common reserves and standard mechanisms, and the strictly larger limit of the optimal ratio | `proposition7_i`, `proposition7_ii` | Proved |
| Proposition A-1 | Explicit form of the optimal auction | `theorem1_law`, `theorem1_lottery`, `theorem1`, `full_supply` | Proved |
| Lemma 5 | Service probabilities and payments | `lemma5` | Proved |
| Proposition B-1 | All optimal lotteries over the two formats | `propositionB1`, `reverse_order` | Proved |
| Proposition C-1 | Closed form for the fixed reserve | `theorem3` | Proved |
| Proposition C-2 | Closed form for the random reserve | `theorem4`, `mid_root` | Proved |
| Table 1 | The three regimes | `theorem1_formats`, `theorem2`, `slacks` | Proved |
| Figure 2 | Two units and three buyers on `[0.3,1]` | `running_example`, `running_example_reserve` | Proved |
| Figure 3 | Eight buyers at `a=0.2` | `figure3` | Proved |
| Table 2 | When restrictions on the auction are costly | `table2`, `aF32`, `aZero32`, `proposition6_cutoffs32`, `tau_values` | Proved |
| Table 3 | Guaranteed shares for eight buyers | `table3`, `table3_gains`, `ratio_standard_le` | Proved |
| Figure 4 | Curves of the ratios for eight buyers | `theorem6`, `proposition6`, `ratio_floor`, `ratio_direct`, `table3`, `guarantee_range` | Partly |
| Figure 5 | Limits of the ratios in large markets | `proposition7_i`, `large_limit_low`, `large_limit_high`, `existsUnique_root` | Partly |

Table 3 is proved entry by entry: each printed percentage is within 0.05 points of the exact ratio, and each entry of the third row for four and seven units is a proved upper bound. For Figure 4, the equations that define the curves are proved, and so are the values at the points used in the text and in Table 3. The same holds for Figure 5: the formulas for the limits are proved, and the plotted curves and the gains of 17 to 21 points read from them are not certified.

## Claims in the text without a number

The list follows the paper. Displayed equations and steps inside proofs are in [CORRESPONDENCE.md](CORRESPONDENCE.md).

| Place | Claim | Lean declarations | Status |
| --- | --- | --- | --- |
| Section 2.3 | Prices in both formats, truthfulness for every coin | `vick_critPrice`, `pool_critPrice`, `lotteryAuction_truthful` | Proved |
| Section 2.4 | Reserves below the floor, normalization, `a=b` | `reserve_clamp`, `normalization`, `value_degenerate`, `ratio_degenerate` | Proved |
| Section 3.1 | The table of revenues for 0, 1 and 2 high bids | `tradeoff_table` | Proved |
| Section 3.1, Appendix A.1 | The averaged tradeoff (2) and the expected discounts | `expected_revenue`, `averaged_tradeoff`, `expected_discounts` | Proved |
| Section 3.1, Section 3.4 | Which format earns more, for every number of units, and the case `a=0` | `tradeoff_sign` | Proved |
| Section 3.2 | The two formats compared at the worst case in the three regimes | `formats_at_Fstar` | Proved |
| Section 3.2 | A unit for every buyer | `full_supply`, `full_supply_e`, `standard_full` | Proved |
| Section 3.3 | The auction, the worst case and the value do not depend on a low floor | `table_low`, `theorem1` | Proved |
| Section 3.3 | The formats can be used in the reverse order | `reverse_order` | Proved |
| Section 3.3 | The worst case is regular, and knowing that the distribution is regular does not help | `isRegular_erLaw`, `virtual_erLaw`, `regular_no_help` | Proved |
| Section 3.3, Appendix A.3 | Dependent values: the ratio, common reserves, and an example without positive dependence | `proposition1_ratio`, `proposition1_reserve`, `dependence_needed` | Proved |
| Section 3.4, Appendix A.4 | The regret per unit rises with the number of units | `proposition3_i`, `StepRel.regret_lt` | Proved |
| Section 4.4 | All optimal mechanisms serve each bid equally often and collect the same payment at the worst case | `lemma5`, `theorem2_printed` | Proved |
| Section 5.1 | No reserve: value (12) and unique worst case | `noReserve_value`, `noReserve_worst` | Proved |
| Section 5.2 | Monotone and continuous dependence of the reserve on the floor | `random_reserve_statics` | Proved |
| Section 5.2 | Regrets 0.808, 0.683 and 0.674 in the running example, and the cutoff 0.176 | `three_two_regret`, `running_example`, `aF32` | Proved |
| Section 5.2 | Regrets 1.138, 1.116 and 0.867 for four units, eight buyers and `a=0.5` | `eight_four_regret` | Proved |
| Section 6.1 | The lower bound 0.682 in the running example | `section6_lower` | Proved |
| Section 6.2, Appendix D.1 | The formula for `a_s` and its comparison with `a_0` | `theorem5_printed`, `gj_last`, `aS_order` | Proved |
| Section 6.2, Appendix D.2 | The rule for the last unit, its gain and an explicit probability | `last_revenue`, `gain_at_gap`, `gain_lower`, `ResHyp.improvement_explicit` | Proved |
| Section 6.3 | The bound of Lemma 4 equals `V_R` if `k=1` or `a≥a_s` | `lemma4_bound_eq` | Proved |
| Section 6.4 | Standard mechanisms have a saddle point if and only if `a≤a̲`. For `a>a̲` some standard mechanism does better than `V_S` against any given distribution | `no_saddle_point`, `known_law_better` | Proved |
| Section 7.1, Appendix E.1 | The ratio is the zero of the minimax value; a floor of zero | `secant_lower`, `secant_upper`, `ratio_zero`, `ratio_zero_floor`, `no_law_forces_zero` | Proved |
| Section 7.1, Appendix E.1 | `τ` is lower than the cutoff `a̅` for regret | `tauCut_lt_aHigh` | Proved |
| Section 7.1 | For eight buyers, `τ<0.01` for one and two units and `τ≈0.48` for seven | `tauCut_eight` | Proved |
| Section 7.1 | For three buyers, two units and `a=0.3`, the ratio-optimal auction only pools and the regret-optimal auction uses both formats | `ratio_pools_regret_mixes` | Proved |
| Section 7.1 | For `a≤τ`, the worst case starts at `a` and `α=A(a)/W(a)` | `theorem6_printed` | Proved |
| Section 7.1 | The ratio for `k=n`, with a random reserve and with no reserve | `ratios_full` | Proved |
| Section 7.2 | A fixed reserve above the floor has ratio zero, and the best fixed reserve is no reserve | `fixed_ratio_zero`, `proposition6` | Proved |
| Section 7.3 | The gains from each feature | `table3_gains` | Proved |
| Section 7.3 | The guarantee falls with the number of units | `proposition5_i` | Proved |
| Section 7.3 | Between about 30% and 50% at `a/b=0.1`, and between 59% and 81% at `a/b=0.5` | `guarantee_range`, `guarantee_tenth_single` | Proved |
| Section 1.1, Section 7.3, Appendix E.3 | With eight buyers, standard mechanisms gain at most 1.3 points over the best random reserve for every `k` and `a/b` (at most 1.29 on a grid) | None. Computed on a grid in [numerics/standard_gain.py](numerics/standard_gain.py). `table3` proves the ratios and upper bounds in Table 3 | Computed, not formalized |
| Section 7.3 | The advantage of the lottery for `k=n/2` and `a/b=0.5`: 3.9, 7.7 and 12.7 points for 2, 8 and 64 buyers | `lottery_gain_half` | Proved |
| Section 7.3, Section 1.1 | The limits 73.1% and 59.1% for `θ=a=1/2`, and 47.7% and 41.9% for `θ=0.75` and `a=0.25` | `large_half`, `large_limit_low`, `proposition7_i`, `large_numbers` | Proved |
| Section 7.3 | For low `a`, the limit is the ratio for a single buyer whose value is at least `a/θ` | `large_single_buyer` | Proved |
| Appendix E.3 | The bounds (E-7) for every `n≥k≥1`, with `δ≤1/(2√k)` | `large_bounds` | Proved |
| Appendix E.3 | The optimal ratio is the minimum of `R_n`, and the limit (E-8) of `R_n` | `ratio_eq_Rn`, `Rn_near`, `Rlim_low` | Proved |
| Appendix E.3 | Both formulas for the limit, the unique `x`, the cutoff in `(0,θ)`, and `e/(1+e)` for `a=θ=1/2` | `large_limit_low`, `large_limit_high`, `existsUnique_root`, `large_cutoff`, `limit_strict`, `large_half` | Proved |
| Appendix E.3 | Upper bound on the ratio of every standard mechanism | `ratio_standard_le` | Proved |
| Appendix F | The definition of a generous auction, for every reserve distribution on `[a,1]` | `genAuction`, `generous_iff`, `generous_standard` | Proved |
| Appendix F | Every generous auction has regret `V_a` at the worst case without a reserve. It is strictly worse than the best common random reserve if `a<a₀` | `generous_loss_worst`, `generous_worse_all` | Proved |
| Appendix F | For `a≥a₀`, no reserve is optimal among standard mechanisms and is a generous auction | `generous_floor` | Proved |
| Appendix F | Two buyers and `a=1/2`: `a₀=2/3`, at least 0.25 and about 0.247 | `two_one_regret`, `generous_worse_all` | Proved |
