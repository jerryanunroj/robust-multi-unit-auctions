import RobustMultiUnitAuctions
import Lean.Util.CollectAxioms

/-!
# Axiom audit

Run with `lake env lean Audit.lean`.

1. Every declaration of the project (including private and automatically generated ones) is checked to
   depend only on `propext`, `Classical.choice` and `Quot.sound`. The command fails otherwise.
2. It also fails if the project declares an axiom, or an `unsafe`, `opaque` or `partial` constant.
3. The axioms of the main results are printed one by one.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut thms := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`RobustMultiUnitAuctions).isPrefixOf m do continue
    count := count + 1
    if info matches .thmInfo _ then thms := thms + 1
    if info matches .axiomInfo _ then throwError "project axiom: {c}"
    if info matches .opaqueInfo _ then throwError "opaque constant: {c}"
    if info.isUnsafe || info.isPartial then throwError "unsafe or partial: {c}"
    let ax ← liftCoreM (collectAxioms c)
    if ax.any (fun a => !allowed.contains a) then bad := bad.push (c, ax)
  unless bad.isEmpty do throwError "unexpected axioms: {bad}"
  logInfo m!"{count} project declarations ({thms} theorems) checked; all depend only on {allowed}"

namespace RMUA
#print axioms value_coins
#print axioms ratio_coins
#print axioms Mechanism.toCoins_spec
#print axioms critMech_exPostTruthful
#print axioms lotteryAuction_truthful
#print axioms Mechanism.payment_identity
#print axioms normalization
#print axioms Mechanism.lemma1_revenue_bound
#print axioms Mechanism.le_loss
#print axioms vick_revenue
#print axioms pool_revenue
#print axioms Bench_eq
#print axioms loss_lottery
#print axioms averages_eq
#print axioms HV_strictAntiOn
#print axioms HP_strictAntiOn
#print axioms HV_lt_HP
#print axioms theorem1
#print axioms theorem1_law
#print axioms theorem1_lottery
#print axioms theorem1_formats
#print axioms theorem1_earnings
#print axioms sampling
#print axioms posted_price
#print axioms prop3_k
#print axioms prop3_n
#print axioms prop3_lam
#print axioms corollary1
#print axioms theorem2
#print axioms theorem2_standard
#print axioms theorem2_standard_uniform
#print axioms departure
#print axioms hasDerivAt_Vopt
#print axioms value_of_support
#print axioms theorem4
#print axioms random_reserve_statics
#print axioms theorem3
#print axioms lemma4
#print axioms theorem5
#print axioms theorem6
#print axioms proposition6
#print axioms ratio_direct
#print axioms full_supply
#print axioms ratios_full
#print axioms fixed_price_full
#print axioms floor_price_full
#print axioms value_degenerate
#print axioms ratio_degenerate
#print axioms no_law_forces_zero
#print axioms proposition4
#print axioms propositionB1
#print axioms finite_lottery
#print axioms finite_price_lottery
#print axioms Rev_gen
#print axioms no_generous_optimal
#print axioms generous_counterexample
#print axioms generous_worse
#print axioms example1
#print axioms running_example
#print axioms figure3
#print axioms running_example_reserve
#print axioms three_two_gains_ratio_low
#print axioms three_two_gains_regret_low
#print axioms three_two_gains_high
#print axioms table2
#print axioms three_two_regret
#print axioms three_two_ratio
#print axioms proposition6_cutoffs32
#print axioms aF32
#print axioms aZero32
#print axioms intro_three_buyers
#print axioms price_unique
#print axioms price_det_strict
#print axioms reverse_order
#print axioms bound_sharp
#print axioms revenue_posPart_finite
#print axioms Lottery.HasDensities.layers
#print axioms ResHyp.improvement
#print axioms last_revenue
#print axioms ratio_floor_saddle
#print axioms ratio_rand
#print axioms det_full
#print axioms ratio_zero_floor
#print axioms ResHyp.improvement_explicit
#print axioms floor_payment_cond
#print axioms reserve_payment_cond
#print axioms floor_best_iff
#print axioms common_flat
#print axioms hasDerivAt_Vopt_low
#print axioms price_round
#print axioms uniform_implementation
#print axioms PhiS_unique
#print axioms theorem1_units
#print axioms proposition1
#print axioms proposition1_ratio
#print axioms proposition1_reserve
#print axioms dependence_needed
#print axioms Dem.proposition2
#print axioms Dem.proposition2_law
#print axioms Dem.proposition2_lottery
#print axioms Dem.proposition2_formats
#print axioms Dem.proposition2_cutoffs
#print axioms Dem.aHigh_eq_one
#print axioms Dem.sum_mul_le_unitSum
#print axioms ratio_standard_le
#print axioms table3
#print axioms table3_gains
#print axioms guarantee_falls
#print axioms guarantee_range
#print axioms guarantee_tenth_single
#print axioms tau_values
#print axioms averaged_tradeoff
#print axioms expected_discounts
#print axioms tradeoff_sign
#print axioms tradeoff_table
#print axioms isRegular_erLaw
#print axioms virtual_erLaw
#print axioms regular_no_help
#print axioms lemma5
#print axioms theorem2_printed
#print axioms theorem3_printed
#print axioms theorem4_printed
#print axioms theorem5_printed
#print axioms formats_at_Fstar
#print axioms section6_wins
#print axioms section6_lower
#print axioms StepRel.regret_lt
#print axioms StepRel.ratio_lt
#print axioms StepRel.tau_lt
#print axioms value_eq_max
#print axioms tauCut_spec
#print axioms tauCut_unique
#print axioms proposition3_i
#print axioms proposition3_ii
#print axioms proposition5_i
#print axioms proposition5_ii
#print axioms theorem6_printed
#print axioms tauCut_lt_aHigh
#print axioms tauCut_eight
#print axioms ratio_pools_regret_mixes
#print axioms no_saddle_point
#print axioms known_law_better
#print axioms lemma4_printed
#print axioms lemma4_bound_eq
#print axioms gen_ge_ordinary
#print axioms generous_iff
#print axioms generous_standard
#print axioms generous_loss_worst
#print axioms generous_worse_all
#print axioms generous_floor
#print axioms eight_four_regret
#print axioms two_one_regret
#print axioms lottery_gain_half
#print axioms large_bounds
#print axioms proposition7_i
#print axioms proposition7_ii
#print axioms large_limit_low
#print axioms large_limit_high
#print axioms existsUnique_root
#print axioms limit_strict
#print axioms large_cutoff
#print axioms large_half
#print axioms large_numbers
#print axioms large_single_buyer
#print axioms Rlim_low
#print axioms ratio_eq_Rn
end RMUA
