# Correspondence between the paper and the Lean development

Numbers of results and equations are those of the [paper](paper/robust-multi-unit-auctions.pdf). A number in parentheses, such as (6) or (A-5), is an equation. All Lean names live in the namespace `RMUA`. Names with a prefix such as `Mechanism.` or `ThrHyp.` live in the corresponding sub-namespace. Files are in [RobustMultiUnitAuctions/](RobustMultiUnitAuctions/).

There is no `sorry`, no project axiom and no compiled evaluation (`native_decide`). Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. [Audit.lean](Audit.lean) checks this for the whole project.

The names follow the paper where possible. The table lists the symbols that are written differently.

## 0. Notation

| Paper | Lean |
| --- | --- |
| atom `μ`, lowest value `u`, shift `c` | `xOpt`, `uOpt`, `cOpt` (`x,u,c`) |
| lower and upper cutoffs `a̲`, `a̅` | `aLow`, `aHigh` |
| `a₀`, `a_f`, `a_s`; `a(λ)` in Appendix E.2 | `aZero`, `aF`, `aS`; `aOf` |
| `π`, `π₀`; `F̃_{π,r}`; lower end `r` of the reserve range | `p`, `pZero`; `gapLaw s p 1`; `s` |
| `H_V`, `H_P`, `Γ`, `Θ`, `Δ`, `Ψ` | `HV`, `HP`, `Gam`, `Theta`, `Delta`, `Psi` |
| `A_P`, `b_j`, `γ`, `h`, `P_j` | `AP`, `bfun`, `gam`, `h`, `binP (n-1) j` |
| `σ=A/W`, `Λ=1/H_P`, `S` | `alphaZero`, `LamP`, `Sf` (`α₀`, `Λ` in comments) |
| `τ` | `tauCut` |
| `w=1-c` in Appendices A.4 and E.1 | `wS` |
| `Ŵ(y,π)` | `Wd` |
| `φ(s,q)`, `max_q φ(s,q)` in Appendix C.1 | `fline`, `JJ` |

## 1. How the model is represented

| Paper | Lean | Comment |
| --- | --- | --- |
| Laws `𝓕` on `[a,b]` | `IsLaw a b F`, `Laws a b` | Any Borel probability measure on `ℝ` with `F([a,b]ᶜ)=0`. No density, continuity or gap condition. |
| Values `F^{⊗n}` | `iid n F` | Product measure on `Fin n → ℝ`. |
| `v^{(j)}`, `v^{(n+1)}=0` | `ordStat v j`, `topSum k v` | `topSum k v` is the sum of the `k` largest values. |
| Class `𝓜` (Section 2.1) | `Mechanism n k a b` | Expected allocation `x` and payment `p`, Borel measurable; feasibility, DSIC and ex post IR at every profile in `[a,b]^n`. No symmetry, sign or integrability condition on payments. |
| Randomization | `CoinMechanism n k a b` | Explicit coins with law `μ`; every realization serves at most `k` distinct buyers. `CoinMechanism.toMechanism` gives the expected rules. |
| The two descriptions agree | `Mechanism.toCoins_spec`, `value_coins`, `ratio_coins`, `univ_coins`, `standard_coins` | Every `Mechanism` is induced by coins, so a statement about all `Mechanism`s is a statement about all randomized mechanisms. |
| Truthful for every coin | `CoinMechanism.ExPostTruthful` | Proved for every lottery over the two formats: `lotteryAuction_truthful`. |
| Benchmark `Bench(F)` | `Bench n k F` | A real number. |
| `Rev(M,F)`, `Loss_λ` | `Rev M F`, `loss lam M F` | Values in `EReal`. `Rev` is (integral of the positive part) − (integral of the negative part). The positive part is finite for every mechanism and law (`revenue_posPart_finite`), so `∞-∞` never occurs, and the loss may be `+∞`. |
| `V_𝓒(λ)`, `α_𝓒` | `value lam 𝓒`, `ratio 𝓒` | Infimum of suprema, and supremum of infima over laws with `Bench>0`, in `EReal`. |
| "`M` is optimal in `𝓒`" | `IsOptimal lam 𝓒 M` | `M ∈ 𝓒` and its worst loss equals the value. |
| Standard mechanisms | `Mechanism.IsStandard`, `standard` | No service when `v_i < v^{(k)}`; ties are unrestricted. |
| Mandatory sale | `mandatory` | `Σ x_i(v) = k` at every profile. |
| `Vick(s)`, `Pool(s)` | `vickWins`, `poolWins`, `critPay`, `critMech` | Winning rules at a realized priority permutation. A winner pays the infimum of her winning reports in `[a,b]`. |
| Lottery over formats and thresholds | `Lottery a b`, `lotteryAuction` | Two arbitrary sub-probability measures `KV`, `KP` with total mass one. The priority order is an independent uniform permutation. |
| `𝓜_rand`, `𝓜_det`, `𝓜_a` | `randReserve`, `detReserve`, `noReserve` | `mem_detReserve_iff`, `mem_noReserve_iff` show that the last two are exactly the fixed reserves and the floor reserve. |

Three conventions deserve a remark.

1. A rule is a function on all of `Fin n → ℝ`, but its properties are required only on `[a,b]^n`. Values outside the box never matter, since every law puts probability one on the box.
2. A deviation of buyer `i` is `Function.update v i t`. An average over the rivals of `i` is written as an integral over the full profile law of a function that does not depend on coordinate `i`.
3. Cutoffs such as `a̲` are defined as "the solution of the equation, if there is one". Existence and uniqueness are theorems (`aLow_spec`, `aLow_unique`, `aHigh_spec`, `aHigh_unique`, `pZero_spec`, `existsUnique_qf`, `mid_root`).

The structures `ThrHyp`, `ResHyp`, `FormatRule`, `Lottery.HasDensities` and `Control` bundle hypotheses for intermediate lemmas. They are discharged from the paper's assumptions by `thrHyp_opt`, `thrHyp_mandatory`, `resHyp_table`, `exists_formatRule`, `ResHyp.lottery_has` and `ThrHyp.control_of_optimal`.

## 2. Main results

| Result | Lean | What the statement contains |
| --- | --- | --- |
| Section 2.4, normalization | `normalization` | For `b>0`, in each of the six classes: regret values scale by `b`, ratios are unchanged. `isOptimal_scale`, `scale_lotteryAuction` and `isLaw_scale` carry over optimal mechanisms, thresholds and laws. `theorem1_units` states Theorem 1 on `[a,b]` in the original units. |
| Theorem 1, Proposition A-1 | `theorem1_law` | `F*` is a law with survival function (3) and an atom `x` at one. |
| | `theorem1_lottery` | The threshold has the CDF (A-5), continuous from 0 at `u` to 1 at 1; the format follows the larger term. |
| | `theorem1_formats` | Vickrey only for `a≤a̲`, pooling only for `a≥a̅`, one switch and both formats with positive probability in between. |
| | `theorem1` | Truthfulness for every coin; both saddle inequalities against all laws and all mechanisms; the value (A-6); `F*` is the unique worst law of this auction and a worst law of every optimal mechanism. |
| | `exists_formatRule`, `theorem1_earnings`, `Vopt_regret`, `posted_price`, `sampling`, `uniform_implementation` | Existence of the format rule, the claims after the theorem, and the implementation from one uniform draw. |
| Proposition 3 | `proposition3_i` | The minimax regret is positive and finite, rises strictly with `k` and falls strictly with `n`, for all `k≤n` and `0≤a<1`. The regret per unit rises strictly with `k`. |
| | `proposition3_ii` | Strict monotonicity of `a̲` and `a̅` in `k`, `n` and `λ`, for `k<n`. The one-step versions are `prop3_k`, `prop3_n` and `prop3_lam`. |
| Lemma 1 | `Mechanism.lemma1_revenue_bound`, `Bench_erLaw` | The revenue bound for every mechanism, and the benchmark. |
| Lemma 2 | `HV_strictAntiOn`, `HP_strictAntiOn`, `HV_pos`, `HV_lt_HP`, `HP_lt_inv_h`, `Gam_strictAntiOn`, `tendsto_HV_zero`, `tendsto_HP_zero`, `tendsto_HV_one`, `tendsto_HP_one`, `tendsto_Gam_one` | Monotonicity, ordering and endpoint limits. |
| Lemma 3 | `Lottery.HasDensities.layers`, `hasDerivAt_ell`, `slope_antitoneOn`, `slope_strictAntiOn` | (10) for every law, and the monotone slope (A-8). |
| Proposition 1 | `proposition1` | `DepLaws` contains the joint laws on `[a,1]^n` that are exchangeable and affiliated, or i.i.d. conditional on a state. The auction of Theorem 1 is optimal against all of them, with the same value, and i.i.d. draws from `F*` are a worst case. |
| | `proposition1_ratio`, `proposition1_reserve`, `dependence_needed` | The same for the ratio and for the best common reserve, and the two-buyer example without positive dependence. |
| Proposition 2 | `Dem.proposition2`, `Dem.proposition2_law`, `Dem.proposition2_lottery`, `Dem.proposition2_formats` | Buyers who want up to `d` units. `UnitMechanism` is the class of mechanisms for this model. Saddle point, value, unique worst case and the three regimes. |
| | `Dem.proposition2_cutoffs`, `Dem.aHigh_eq_one` | The comparison with the cutoffs under unit demand, and the condition for the exceptional case `a̅=1`. |
| Theorem 2, Lemma 5 | `theorem2_printed`, `lemma5` | The statements as printed, including the average payment `p̄(t)=tX(t)-∫X` and its integrability. |
| | `theorem2` | Service probabilities (B-6) at every `t∈[a,1]`, `X(a)=Θ(x)`, and `nΔ(x)` unsold units, for every optimal mechanism. |
| | `theorem2_standard_uniform`, `theorem2_standard` | For `a>a̲` one perturbed law beats all standard mechanisms uniformly; hence `V_std>V`. |
| | `departure` | Every optimum departs from standard allocations with positive probability under `F*`. |
| Corollary 1 | `corollary1` | Saddle point and value for mandatory sale at every `a`; strictly costly iff `a<a̅`. |
| Theorem 4, Proposition C-2 | `theorem4_printed` | Theorem 4 in the form of the main text. |
| | `mid_root`, `theorem4`, `VR_low`, `VR_high`, `random_reserve_statics` | Unique root, saddle point, CDF `K`, value (C-6), uniqueness of the reserve law and of its worst marginal, the two outer regimes, comparative statics. |
| Theorem 3, Proposition C-1 | `theorem3_printed` | Theorem 3 in the form of the main text. |
| | `theorem3` | `q_f`, `0<a_f<min{t_f,a_0}`, the value, all optimal fixed reserves, nonattainment and the approximating laws, and when randomization helps. |
| Theorem 5 | `theorem5_printed` | Theorem 5 in the form of the main text, with `a_s=π₀/g_{k-1}(π₀)`. |
| | `theorem5`, `aS_order` | All cases, for `k=1` and `1<k<n`, and when no reserve is optimal. |
| Lemma 4 | `lemma4_printed` | The statement in words, for all `k≤n`. For each set `J` of numbers below `k`, `acceptAuction J` breaks ties at random, charges no reserve to a buyer with `j∈J` high rivals and the reserve `r` otherwise. The smallest loss of these auctions at `F̃_{π,r}` bounds the worst-case loss of every standard mechanism from below. |
| | `lemma4` | The same bound as the formula (D-2), for every (possibly asymmetric) standard mechanism. |
| | `lemma4_bound_eq` | The bound equals `V_R` if `a≥a_s`, or if `k=1` and `a̲<a<a₀`. |
| Proposition 4 | `proposition4` | The strict inequality for `a>a̲` and the equality for `a≤a̲`. |
| | `no_saddle_point`, `known_law_better` | Standard mechanisms have a saddle point iff `a≤a̲`. For `a>a̲`, every law admits a standard mechanism with a loss below `V_S`. |
| Theorem 6 | `theorem6_printed` | Theorem 6 in the form of the main text, with `τ=tauCut n k`. |
| | `theorem6` | Unique `τ`, the ratio in both regimes, the unique root of (E-2), a saddle point for the ratio, the formats used, and both strict comparisons. |
| Proposition 5 | `proposition5_i`, `proposition5_ii` | The ratio for all `k≤n`, including steps that end at `k=n`, and `τ` for `k<n`. |
| Proposition 6 | `proposition6` | Unique cutoffs `τ₀≤τ_s`, equal for `k=1` and strictly ordered for `k>1`, with all comparisons. |
| Proposition 7 | `proposition7_i` | For all sequences with `1≤k≤n` and `k→∞`, including `k=n`, both ratios converge to `1/(1-log a)`. |
| | `proposition7_ii` | If `n→∞` and `k/n→θ∈(0,1)`, which implies `k→∞`, the optimal ratio converges to a number above `1/(1-log a)`. `large_limit_low` and `large_limit_high` give the number. |
| Proposition B-1 | `propositionB1`, `reverse_order` | The characterization of optimal lotteries, uniqueness in the outer regimes, the extreme CDFs (B-10), and mixtures. The lottery with the largest CDF uses the formats in the reverse order, with the switch equation. |

## 3. Displayed equations

| Paper | Lean |
| --- | --- |
| Section 4.1 definitions, (6) | `A`, `D`, `L`, `I`, `J`, `HV`, `HP`, `hasDerivAt_A`, `n_mul_L`; `aLow_spec`, `aHigh_spec`, `aLow_lt_aHigh` |
| (3), `Δ`, (A-5), (A-6) | `erLaw`, `tail_erLaw`, `Fstar`; `Delta`; `Gthr`; `Vopt` |
| (B-1) | `Mechanism.xi_mono`, `Mechanism.payment_identity`, `Mechanism.Rev_normalize`, `Mechanism.normalize_p_mem` |
| (5), (B-2), (7) | `Mechanism.lemma1_revenue_bound`, `identity_erLaw`, `Bench_eq` |
| `Ψ` in Section 4.1, its derivative and maximizer | `Psi`, `psi_le_loss`, `bound_sharp`, `hasDerivAt_Psi_low`, `hasDerivAt_Psi_high`, `Psi_xOpt`, `Psi_lt_Vopt` |
| (A-1), (B-3), (B-4) | `A_sub_C`, `hasDerivAt_C`, `q_mul_dD`, `h_strictMonoOn`; `averages_eq`; `hasDerivAt_HV`, `hasDerivAt_HP` |
| `Θ`, (A-7) | `Theta`, `slacks` |
| (A-3) | `vick_revenue`, `pool_revenue`, `vick_critPrice`, `pool_critPrice` |
| (2) | `averaged_tradeoff`, `expected_discounts` |
| (A-2), (A-4) | `L_eq_sum`, `gam_eq_sum`, `gam_monotoneOn`, `gam_div_strictMonoOn`, `AP_eq`, `AP_deriv_eq` |
| (10), (A-8) | `Lottery.HasDensities.layers`, `slope` |
| (A-9), (11) | `ThrHyp.hasDerivAt_GV`, `ThrHyp.hasDerivAt_GP`, `ThrHyp.dens_bound`; `GV`, `GP` |
| (4), (B-6), (B-8) | `theorem1`, `theorem2`, `eq_atom`; support information: `hasDerivAt_Vopt`, `hasDerivAt_Vopt_low` (including `a=0`), `value_of_support` |
| (8), (9), (12) | `Rev_vick`, `integral_vick`, `integral_pool`, `Va`, `noReserve_worst`, `noReserve_value` |
| `Ŵ` in (C-6), (13), (C-3), (C-4), `a₀` | `Bench_gap`, `gj`, `gg_eq_sum`, `RV_gap_floor`, `RV_gap_high`, `RV_gap_low`, `floor_best_iff`, `aZero_order`; the payments behind (13): `floor_payment_cond`, `reserve_payment_cond` |
| (C-5), `K`, (C-6) | `Hcap`, `Hcap_eq_average`, `Kcdf`, `VR` |
| `q_f,t_f,V_f,a_f`, (C-1), (C-2) | `qf`, `tf`, `Vf`, `aF`; `JJ`, `JJ_maximizer`, `worstLoss_vick`; `wf`, `wf_eq`, `wf_strictAnti` |
| `a_s`, the gain condition, (D-1), the gain `κ` in Section 6.2 and Appendix D.2 | `aS`, `gj_last`, `gaincond`, `last_revenue`, `gain_at_gap` |
| (D-2), its consequence in Appendix E.3 | `stdLower`, `lemma4`; `ratio_standard_le` |
| (E-7), `δ` | `large_bounds`, `shortfall`, `shortfall_le` |
| `R_n`, (E-8), the equation for `x` | `Rn`, `ratio_eq_Rn`, `Rn_near`; `Rlim`, `Rlim_low`; `existsUnique_root` |
| (E-1) | `secant_lower`, `secant_upper`, `ratio_zero`, `near_optimal`, `ratio_optimal_iff`, `ratio_saddle` |
| (A-11), (E-3) and the comparison in Appendix A.4 and Appendix E.1 | `StepRel`, `stepRel_unit`, `stepRel_buyer`; `step_bound`; `value_eq_max`, `StepRel.regret_lt`, `StepRel.ratio_lt`, `StepRel.tau_lt` |
| (E-2), (E-4), (E-6) | `AlphaPool`, `theorem6`; `ratio_floor`, `ratio_floor_saddle`, `ratio_rand`; `ratio_direct` |
| the random price and value for `k=n` | `priceLaw`, `priceLottery_cdf`, `price_payment`, `Vfull`, `full_supply` |
| (B-7) | `first_variation`, `service_of_optimal` |
| (A-10) | `proposition1` and the lemmas in `DependenceLevel.lean` |
| (B-9), (B-10), (B-11) and the two identities after it | `Control`, `ThrHyp.cdf_bounds`, `ThrHyp.prod_D`, `ThrHyp.prod_J`, `ThrHyp.weight_P`, `ThrHyp.weight_V` |
| the quantile form of the benchmark, (D-3) | `Bench_vq`, `known_revenue`, `known_loss` |
| the crossing of `S` in Appendix E.1, (E-5) | `cross_eq`, `Sf_crossing`; `odds_aOf`, `odds_aZero`, `odds_aS`, `odds_strictMono`, `crossing_aZero`, `crossing_aS` |

## 4. Claims in the text and in the appendices

| Paper | Lean |
| --- | --- |
| Section 3.2, `k=n` | `standard_full`, `full_supply`, `full_supply_e`, `fixed_price_full`, `floor_price_full`, `ratios_full` |
| Section 3.1 | `tradeoff_table`, `averaged_tradeoff`, `tradeoff_sign` |
| Section 3.3, four features | `theorem1`, `uOpt`, `theorem2`, `theorem1_formats`, `reverse_order`, `regular_no_help` |
| Section 6.1, numbers | `section6_lower` |
| Table 3 and Section 7, numbers | `table3`, `table3_gains`, `tauCut_eight`, `ratio_pools_regret_mixes`, `guarantee_range`, `lottery_gain_half`, `large_numbers` |
| Section 5.2, numbers for eight buyers | `eight_four_regret` |
| Section 2.4, `a=b` | `value_degenerate`, `ratio_degenerate` |
| Appendix E.1, `a=0` | `ratio_zero_floor`, `positive_reserve_zero`, `no_law_forces_zero` |
| Appendix C.2 | `ResHyp.cdf_unique`, `theorem4` |
| Appendix C, one unit | `tf_k1`, `aZero_k1` |
| Appendix D.2 | `gain_lower`, `ResHyp.Bbeta_margin`, `ResHyp.improvement_explicit`, `ResHyp.improvement` |
| Appendix D.4 | `map_grade`, `map_Yr`, `known_revenue`, `known_loss`, `PhiS_max`, `PhiS_unique`, `PhiS_lt_std` |
| Appendix E.1, Appendix E.2 | `cross_eq`, `Sf_crossing`, `crossing_aZero`, `crossing_aS`, `ratio_direct` |
| Appendix F | `generous_iff`, `generous_standard`, `generous_loss_worst`, `generous_worse_all`, `generous_floor`, `two_one_regret` |
| Figure 2, Figure 3, Table 2 | `running_example`, `running_example_reserve`, `figure3`, `table2`, `aF32`, `aZero32`, `proposition6_cutoffs32` |
| Two units and three buyers, all classes | `three_two_regret` |

The library also contains some results from an earlier version of the paper: `tau_values` for one unit, `three_two_ratio`, `guarantee_falls` (now a special case of Proposition 5), `generous_counterexample` and `generous_worse` (both values at 0.51), `ordinary_quarter`, `gen_ge_ordinary`, `section6_wins`, `finite_lottery`, `finite_price_lottery`, `price_unique`, `price_det_strict`, `value_nonpos`, `no_generous_optimal`, `intro_three_buyers`, `three_two_gains_regret_low`, `three_two_gains_ratio_low` and `three_two_gains_high`.

## 5. Where a proof or a formulation departs from the text

The following points differ in formulation or in method.

* **Theorem 1, ties between the formats.** The paper allows either format at ties. The theorems hold for every measurable set `S` of Vickrey thresholds that follows the larger term (`FormatRule`), so the freedom at ties is part of the statement.
* **Proposition B-1, support.** "Densities supported on `[u,1]`" is written as densities that vanish outside `(u,1)`. Endpoints have Lebesgue measure zero.
* **Lemma 5.** The paper moves mass to the floor, and exchanges mass between the value one and a law on `(u,1)` with bounded density. The formal proof moves mass `ε` to a point mass at an arbitrary `t`, with an error bound uniform over all mechanisms, and integrates the resulting inequality.
* **Proposition C-2 uniqueness and Proposition B-1, necessity.** For the first, the paper tests smooth perturbations of the tail. For the second, it differentiates the service probability in Lemma 5. Both formal proofs use the first-order condition for moving mass to a point (`lotVar_worst`). It covers arbitrary reserve measures, singular ones included.
* **(A-11) and Appendix E.1.** The paper integrates `μ^{-m}y` and `μ^{-m}N`. The formal proof uses one lemma for both, `step_bound`: `μ^{-m}(f(μ)-K)` is monotone if `K` bounds the function of the second pair.
* **Lemma 4 in words.** "High" means a bid of at least `r`, as in the paper. Under `F̃_{π,r}` this is the same as a bid above the floor, almost surely.
* **(E-7), upper bound.** The paper draws low values from a continuous law just above `a`, so that ties have probability zero. The formal proof applies Lemma 4 at the law with an atom at `a` and lets the reserve level fall to `a`. Lemma 4 already accounts for ties at the atom.
* **(E-7), lower bound.** It uses the reserve law of the paper. The paper compares revenue and benchmark at every profile, the formal proof compares their expectations under every law.
* **Appendix F.** The strict comparison holds for every `0≤a<a₀`, so the paper's condition `a̲<a` is not needed.
* **(D-3).** The library proves Proposition 4 with one near-optimal quantile rule. The displayed bound with the running supremum `R(q)` is proved in [checks/KnownBound.lean](checks/KnownBound.lean).
* **Uniqueness of the random price for `k=n` (from an earlier version of the paper).** The formal proof compares the integrals `∫_{s≤u} s dK(s)`, first at point masses and then on average.
* **Lemma 4.** Mechanisms are first symmetrized over buyer labels. This simplifies the coloring. The lemma is stated and proved for arbitrary standard mechanisms.
* **Other generous reserves (from an earlier version of the paper).** The perturbation is a mixture with a two-point law in `(s,1)` instead of a smooth change of the survival function. The conclusion holds for every generous auction, whatever its reserve law.
* **Section 3.3, regular distributions.** `F*` has an atom at one, so regularity is stated through the revenue curve: `q ↦ q F⁻¹(1-q)` is concave (`IsRegular`). For the continuous part, `virtual_erLaw` shows that the virtual value is the constant `c`. `regular_no_help` holds for every family of laws that contains `F*`.
* **Numbers.** Printed decimals are proved as inequalities between real numbers. `RatEval.lean` evaluates the polynomials and logarithm bounds in exact rational arithmetic inside the Lean kernel. There is no floating-point step.
* **Finite lottery (from an earlier version of the paper).** The theorem asserts that a lottery with the stated number of choices and guarantee exists. The construction from quantile cells is in the proof.
* **Section 6.3, the 90th percentile.** The remark that a fresh draw exceeds the 90th percentile of a continuous law with probability 1/10 restates the definition of a percentile. It has no separate declaration.
* **Section 7.1, "for each of our classes".** The secant bounds hold for every class of mechanisms. The unique zero holds for every class that contains the no-reserve auction, and all classes in the paper do.

## 6. How to check

~~~sh
lake build
lake env lean Audit.lean
lake env lean checks/KnownBound.lean
grep -rnwE "sorry|admit|axiom|native_decide" RobustMultiUnitAuctions RobustMultiUnitAuctions.lean
~~~

The last command should print nothing. `Audit.lean` takes about two minutes. It fails if any project declaration uses another axiom, and then prints the axioms of the main results.
