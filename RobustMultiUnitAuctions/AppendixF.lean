import RobustMultiUnitAuctions.GenerousLoss
import RobustMultiUnitAuctions.FullSupply2

/-!
# The single-unit comparison

Closed forms for `k = 1`, the case `a = 0`, `λ = 1`, and the counterexample to the generous reserve in an earlier version of the paper. The current
paper no longer contains this counterexample. `SingleUnit.lean` proves its Appendix F.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n : ℕ} {a lam : ℝ}

/-! ### Closed forms -/

theorem D_single (q : ℝ) : D n 1 q = (1 - q) ^ (n - 1) := by
  unfold D binE
  rw [Finset.sum_eq_single 0]
  · simp [binP]
  · intro j _ hj; simp [hj]
  · simp

theorem I_single {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    I n 1 q = -Real.log q - ∑ j ∈ Finset.Icc 1 (n - 1), (1 - q) ^ j / j := by
  have hd : ∀ z ∈ uIcc q 1, HasDerivAt (fun z => Real.log z + ∑ j ∈ Finset.Icc 1 (n - 1), (1 - z) ^ j / j)
      (D n 1 z / z) z := fun z hz => by
    have hz0 : 0 < z := by rw [Set.uIcc_of_le h1] at hz; exact h0.trans_le hz.1
    have hs : HasDerivAt (fun z : ℝ => ∑ j ∈ Finset.Icc 1 (n - 1), (1 - z) ^ j / j)
        (∑ j ∈ Finset.Icc 1 (n - 1), -(1 - z) ^ (j - 1)) z := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      have hj0 : (j : ℝ) ≠ 0 := by rw [Finset.mem_Icc] at hj; exact_mod_cast (by omega : j ≠ 0)
      have := (((hasDerivAt_id z).const_sub 1).pow j).div_const (j : ℝ)
      convert this using 1
      simp; field_simp
    convert (Real.hasDerivAt_log hz0.ne').add hs using 1
    rw [D_single, Finset.sum_neg_distrib]
    have e : ∑ j ∈ Finset.Icc 1 (n - 1), (1 - z) ^ (j - 1) = ∑ j ∈ Finset.range (n - 1), (1 - z) ^ j := by
      rw [Finset.range_eq_Ico]
      have := Finset.sum_Ico_add' (fun j => (1 - z) ^ (j - 1)) 0 (n - 1) 1
      simp only [Nat.add_sub_cancel] at this
      rw [this]; rfl
    have g := geom_sum_mul (1 - z) (n - 1)
    rw [e, div_eq_iff hz0.ne', add_mul, inv_mul_cancel₀ hz0.ne']
    linarith
  have hint : IntervalIntegrable (fun z => D n 1 z / z) volume q 1 := Ddiv_intervalIntegrable h0 one_pos
  unfold I
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.log_one, sub_self]
  have : ∑ j ∈ Finset.Icc 1 (n - 1), (0 : ℝ) ^ j / j = 0 := Finset.sum_eq_zero fun j hj => by
    rw [zero_pow (by rw [Finset.mem_Icc] at hj; omega), zero_div]
  rw [this]; ring

theorem J_single (hn : 1 ≤ n) (q : ℝ) : J n 1 q = ((n : ℝ) - 1) / n * (1 - q) ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hL : L n 1 q = (1 - q) ^ n / n := by
    unfold L
    have hd : ∀ z ∈ uIcc q 1, HasDerivAt (fun z : ℝ => -(1 - z) ^ n / n) (D n 1 z) z := fun z _ => by
      have := ((((hasDerivAt_id z).const_sub 1).pow n).neg).div_const (n : ℝ)
      convert this using 1
      rw [D_single]; simp; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_D.intervalIntegrable _ _), sub_self,
      zero_pow (by omega)]
    ring
  unfold J
  rw [hL, D_single, ← pow_succ', Nat.sub_add_cancel hn]
  field_simp

/-- `a=0`, `λ=1`: the equation for `a̲`, the optimal reserve distribution and the regret. The value and the
reserve distribution hold for every floor `a ≤ a̲`. -/
theorem single_zero_floor (hn : 2 ≤ n) :
    let r := aLow n 1 1
    (r ∈ Set.Ioo (0 : ℝ) 1 ∧ I n 1 r = D n 1 r) ∧
    value 1 (univ : Set (Mechanism n 1 0 1)) = ((n * r * (1 - r) ^ (n - 1) : ℝ) : EReal) ∧
    value 1 (standard n 1 0 1) = ((n * r * (1 - r) ^ (n - 1) : ℝ) : EReal) ∧
    value 1 (randReserve n 1 0 1) = ((n * r * (1 - r) ^ (n - 1) : ℝ) : EReal) ∧
    ∃ ℓ : Lottery 0 1, ℓ.KP = 0 ∧ (∀ t ∈ Set.Icc r 1, ℓ.cdf t = I n 1 (r / t) / D n 1 (r / t)) ∧
      IsOptimal 1 (univ : Set (Mechanism n 1 0 1))
        (lotteryAuction (n := n) (k := 1) le_rfl zero_le_one (by omega) ℓ).toMechanism := by
  intro r
  have hk : 1 ≤ 1 := le_rfl
  have hkn : 1 < n := by omega
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 * HV n 1 r = 1 := aLow_spec hk hkn one_pos
  have hDr := D_pos (n := n) hk hr.1.1.le hr.1.2
  have h1 : I n 1 r = D n 1 r := by
    have := hr.2; unfold HV at this; rw [one_mul, div_eq_one_iff_eq hDr.ne'] at this; exact this
  have hlow := std_low (n := n) hk hkn one_pos le_rfl one_pos (le_of_lt hr.1.1 : (0 : ℝ) ≤ aLow n 1 1)
  have hu : value 1 (univ : Set (Mechanism n 1 0 1)) = ((n * r * (1 - r) ^ (n - 1) : ℝ) : EReal) := by
    rw [value_univ hk hkn one_pos le_rfl one_pos, Vopt_regret hk hkn hr.1.1.le, D_single]
  obtain ⟨-, ⟨ℓ, hK, hc, hopt, -⟩, -⟩ := theorem4 (n := n) (a := 0) hk hkn one_pos le_rfl one_pos
  refine ⟨⟨hr.1, h1⟩, hu, hlow.1 ▸ hu, hlow.2 ▸ hlow.1 ▸ hu, ℓ, hK, fun t ht => ?_, Set.mem_univ _, ?_⟩
  · rw [hc t ⟨hr.1.1.le.trans ht.1, ht.2⟩, pR_low hr.1.1.le, sR_low hr.1.1.le]
    unfold Kcdf
    rw [if_neg (not_lt.2 ht.1), one_mul, one_mul]
    have ht0 := hr.1.1.trans_le ht.1
    have h2 : r ≤ r / t := by rw [le_div_iff₀ ht0]; exact mul_le_of_le_one_right hr.1.1.le ht.2
    rcases ht.1.eq_or_lt with h3 | h3
    · rw [← h3]
      change Hcap n 1 (r / r) 1 = I n 1 (r / r) / D n 1 (r / r)
      rw [div_self hr.1.1.ne', Hcap_of_ge le_rfl, I_one]
      unfold h; rw [D_one hkn]; simp
    · have h4 : r / t < 1 := (div_lt_one ht0).2 h3
      change Hcap n 1 (r / t) 1 = _
      rw [Hcap_one hkn h4]; rfl
  · rw [hopt.2, hlow.1, hlow.2]

/-! ### A lottery with a prescribed reserve distribution -/

theorem exists_reserve_cdf {Φ : ℝ → ℝ} (ha1 : a < 1) (hm : MonotoneOn Φ (Set.Ioc a 1)) (hc : ContinuousOn Φ (Set.Ioc a 1))
    (h0 : ∀ v ∈ Set.Ioc a 1, 0 ≤ Φ v) (h1 : Φ 1 = 1) :
    ∃ ℓ : Lottery a 1, ℓ.KP = 0 ∧ ∀ v ∈ Set.Ioc a 1, ℓ.cdf v = Φ v := by
  set f : ℝ → ℝ := fun x => if x ≤ a then 0 else Φ (min x 1)
  have hmem : ∀ x, a < x → min x 1 ∈ Set.Ioc a 1 := fun x hx => ⟨lt_min hx ha1, min_le_right _ _⟩
  have hf : Monotone f := fun x y hxy => by
    simp only [f]
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact h0 _ (hmem y (not_le.1 h3))
    · exact absurd (hxy.trans h3) h2
    · exact hm (hmem x (not_le.1 h2)) (hmem y (not_le.1 h3)) (min_le_min_right _ hxy)
  set g := hf.stieltjesFunction
  have hlo : ∀ x < a, g x = 0 := fun x hx => by
    rw [hf.stieltjesFunction_eq]
    refine rightLim_eq_of_tendsto (NeBot.ne inferInstance) (tendsto_const_nhds.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy
    simp only [f]; rw [if_pos (le_of_lt hy)]
  have hhi : ∀ x, 1 ≤ x → g x = 1 := fun x hx => by
    rw [hf.stieltjesFunction_eq]
    refine rightLim_eq_of_tendsto (NeBot.ne inferInstance) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : x < y := hy
    simp only [f]; rw [if_neg (by linarith), min_eq_right (by linarith), h1]
  have hmid : ∀ x ∈ Set.Ioo a 1, g x = Φ x := fun x hx => by
    rw [hf.stieltjesFunction_eq]
    refine rightLim_eq_of_tendsto (NeBot.ne inferInstance) ?_
    have h2 : ContinuousAt Φ x := hc.continuousAt (Ioc_mem_nhds hx.1 hx.2)
    refine (h2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hy
    simp only [f]; rw [if_neg (not_le.2 hy.1), min_eq_left hy.2.le]
  have hbot : Tendsto g atBot (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_lt_atBot a] with x hx using (hlo x hx).symm)
  have htop : Tendsto g atTop (𝓝 1) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 1] with x hx using (hhi x hx).symm)
  haveI hP : IsProbabilityMeasure g.measure := g.isProbabilityMeasure hbot htop
  have hIic : ∀ x, g.measure (Set.Iic x) = ENNReal.ofReal (g x) := fun x => by
    rw [g.measure_Iic hbot, sub_zero]
  refine ⟨⟨g.measure, 0, by rw [add_zero]; exact hP, ?_⟩, rfl, fun v hv => ?_⟩
  · rw [add_zero]
    have h2 : g.measure (Set.Iio a) = 0 := by
      rw [g.measure_Iio hbot, leftLim_eq_of_tendsto (NeBot.ne inferInstance) (y := 0)]
      · simp
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx using (hlo x hx).symm
    have h3 : g.measure (Set.Ioi 1) = 0 := by
      rw [← Set.compl_Iic, prob_compl_eq_zero_iff measurableSet_Iic, hIic, hhi 1 le_rfl]; simp
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h2 h3)
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    exact hx
  · unfold Lottery.cdf
    simp only [add_zero]
    rw [measureReal_def, hIic]
    rcases hv.2.eq_or_lt with h2 | h2
    · rw [h2, hhi 1 le_rfl, h1]; simp
    · rw [hmid v ⟨hv.1, h2⟩, ENNReal.toReal_ofReal (h0 v hv)]

/-! ### The counterexample (from an earlier version of the paper) -/

/-- The proposed reserve CDF on `(1/2,1]`. -/
noncomputable def PhiGen (v : ℝ) : ℝ :=
  (Real.log (2 * v) - Real.log 2 / 2 * (2 - 1 / v)) / (Real.log 2 / 2 * (2 - 1 / v))

theorem log_two_gt' : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith

theorem exists_PhiGen : ∃ ℓ : Lottery (1 / 2) 1, ℓ.KP = 0 ∧ ∀ v ∈ Set.Ioc (1 / 2 : ℝ) 1, ℓ.cdf v = PhiGen v := by
  have hl := log_two_gt'
  have hden : ∀ v ∈ Set.Ioc (1 / 2 : ℝ) 1, 0 < 2 - 1 / v := fun v hv => by
    have hv0 : 0 < v := by linarith [hv.1]
    rw [sub_pos, div_lt_iff₀ hv0]; linarith [hv.1]
  have e : ∀ v ∈ Set.Ioc (1 / 2 : ℝ) 1, PhiGen v = 2 / Real.log 2 * (Real.log (2 * v) / (2 - 1 / v)) - 1 := fun v hv => by
    have h2 := (hden v hv).ne'
    have h3 : Real.log 2 ≠ 0 := by linarith
    unfold PhiGen
    set w := 2 - 1 / v
    field_simp
  have hm : MonotoneOn (fun v => Real.log (2 * v) / (2 - 1 / v)) (Set.Ioc (1 / 2 : ℝ) 1) := by
    have hD : ∀ v ∈ Set.Ioc (1 / 2 : ℝ) 1, HasDerivAt (fun v => Real.log (2 * v) / (2 - 1 / v))
        ((1 / v * (2 - 1 / v) - Real.log (2 * v) * (1 / v ^ 2)) / (2 - 1 / v) ^ 2) v := fun v hv => by
      have hv0 : v ≠ 0 := by linarith [hv.1]
      have a1 : HasDerivAt (fun v : ℝ => Real.log (2 * v)) (1 / v) v := by
        have := ((hasDerivAt_id v).const_mul 2).log (by simpa using hv0)
        convert this using 1; simp; field_simp
      have a2 : HasDerivAt (fun v : ℝ => 2 - 1 / v) (1 / v ^ 2) v := by
        have := (hasDerivAt_inv hv0).const_sub 2
        convert this using 1
        · ext z; simp
        · simp
      exact a1.div a2 (hden v hv).ne'
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _) (fun v hv => (hD v hv).continuousAt.continuousWithinAt)
      (fun v hv => ?_) fun v hv => ?_
    · rw [interior_Ioc] at hv; exact (hD v ⟨hv.1, hv.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hv
      rw [(hD v ⟨hv.1, hv.2.le⟩).deriv]
      have hv0 : 0 < v := by linarith [hv.1]
      refine div_nonneg ?_ (sq_nonneg _)
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * v by linarith)
      have h3 : 1 / v * (2 - 1 / v) - Real.log (2 * v) * (1 / v ^ 2) = (2 * v - 1 - Real.log (2 * v)) / v ^ 2 := by
        field_simp
      rw [h3]; exact div_nonneg (by linarith) (sq_nonneg _)
  have hc : ContinuousOn (fun v => Real.log (2 * v) / (2 - 1 / v)) (Set.Ioc (1 / 2 : ℝ) 1) := by
    refine ContinuousOn.div (ContinuousOn.log (by fun_prop) fun v hv => by linarith [hv.1]) ?_ fun v hv => (hden v hv).ne'
    exact continuousOn_const.sub (continuousOn_const.div continuousOn_id fun v hv => by
      have := hv.1; intro h; have h' : v = 0 := h; linarith)
  refine exists_reserve_cdf (by norm_num) ?_ ?_ ?_ ?_
  · intro v hv w hw hvw
    rw [e v hv, e w hw]
    have := mul_le_mul_of_nonneg_left (hm hv hw hvw) (show 0 ≤ 2 / Real.log 2 by positivity)
    linarith
  · refine ContinuousOn.congr ?_ e
    exact (hc.const_mul _).sub continuousOn_const
  · intro v hv
    rw [e v hv]
    have hv0 : 0 < v := by linarith [hv.1]
    -- `log(2v) ≥ 1 - 1/(2v)`
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 2 * v by linarith)
    have h3 : 1 / 2 ≤ Real.log (2 * v) / (2 - 1 / v) := by
      rw [le_div_iff₀ (hden v hv)]
      have : (2 * v)⁻¹ = 1 / 2 * (1 / v) := by field_simp
      rw [this] at h2; linarith
    have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h5 : 1 ≤ 2 / Real.log 2 * (1 / 2) := by
      rw [div_mul_div_comm, le_div_iff₀ (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / Real.log 2 by positivity)
    linarith
  · have h3 : Real.log 2 ≠ 0 := by linarith
    unfold PhiGen; norm_num; field_simp; norm_num

/-- Regret of any generous auction at a point mass `v > a`: `v(1-Φ(v))`. -/
theorem gen_loss_dirac (ha0 : 0 ≤ a) (ha1 : a < 1) (hn : 2 ≤ n) (ℓ : Lottery a 1) (hKP : ℓ.KP = 0) {v : ℝ}
    (hv : v ∈ Set.Ioc a 1) :
    loss 1 (genAuction ha0 ha1.le hn ℓ).toMechanism (Measure.dirac v) = ((v * (1 - ℓ.cdf v) : ℝ) : EReal) := by
  have hF : IsLaw a 1 (Measure.dirac v) := isLaw_dirac ⟨hv.1.le, hv.2⟩
  haveI := reserve_prob ℓ hKP
  rw [loss_gen ha0 ha1 hn ℓ hKP hF, EReal.coe_eq_coe_iff]
  have h0 : (Measure.dirac v : Measure ℝ).real {a} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton a)]; simp [hv.1.ne']
  have hBench : Bench n 1 (Measure.dirac v) = v := by
    have := Bench_mem (n := n) (k := 1) (isLaw_dirac (a := v) (b := v) ⟨le_rfl, le_rfl⟩) (by omega)
    push_cast at this; linarith [this.1, this.2]
  have hRV : ∀ s ∈ Set.Icc a 1, RV n 1 1 (Measure.dirac v) s = (Set.Iic v).indicator (fun _ => v) s := by
    intro s hs
    unfold RV
    rw [wtail_dirac]
    have hC : ∀ a b, a ≤ b → v ≤ a → ∫ t in a..b, C n 1 (tail (Measure.dirac v) t) = 0 := fun a b hab hva => by
      rw [intervalIntegral.integral_congr (g := fun _ => 0)]
      · simp
      · intro t ht; rw [Set.uIcc_of_le hab] at ht
        beta_reduce
        rw [tail_dirac, if_neg (not_lt.2 (hva.trans ht.1)), C_zero]
    by_cases h : s ≤ v
    · rw [if_pos h, Set.indicator_of_mem (show s ∈ Set.Iic v from h), A_one (by omega)]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_comp_tail _ (continuous_C (n := n) (k := 1)) s v)
        (intervalIntegrable_comp_tail _ continuous_C v 1), hC v 1 hv.2 le_rfl]
      have : ∫ t in s..v, C n 1 (tail (Measure.dirac v) t) = ∫ _t in s..v, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ v := by simp [ae_iff]
        filter_upwards [hne] with t ht ht'
        rw [Set.uIoc_of_le h] at ht'
        rw [tail_dirac, if_pos (lt_of_le_of_ne ht'.2 ht), C_one (by omega)]; simp
      rw [this]; simp
    · rw [if_neg h, Set.indicator_of_notMem (show s ∉ Set.Iic v from h), A_zero, hC s 1 hs.2 (not_le.1 h).le]; simp
  unfold lotLoss
  rw [h0, zero_pow (by omega), hKP, integral_zero_measure, hBench,
    integral_congr_ae (ℓ.suppV.mono fun s hs => hRV s hs), integral_indicator_const _ measurableSet_Iic]
  unfold Lottery.cdf
  rw [hKP, add_zero, smul_eq_mul]; ring_nf

/-- `log(51/50)` to nine digits. -/
theorem log_51_50 : |Real.log (51 / 50) - 0.0198026272| < 1 / 10 ^ 9 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := 1 / 51) (by rw [abs_of_nonneg] <;> norm_num) 5
  have h2 : Real.log (1 - 1 / 51) = -Real.log (51 / 50) := by
    rw [← Real.log_inv]; norm_num
  rw [h2, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 51 by norm_num)] at h1
  norm_num [Finset.sum_range_succ] at h1
  rw [abs_lt]; rw [abs_le] at h1
  constructor <;> norm_num at h1 ⊢ <;> linarith [h1.1, h1.2]

/-- **The counterexample from an earlier version of the paper.** The regret at the point mass `51/100` is about `0.276916`, above `1/4`. -/
theorem generous_counterexample (ℓ : Lottery (1 / 2) 1) (hKP : ℓ.KP = 0)
    (hΦ : ∀ v ∈ Set.Ioc (1 / 2 : ℝ) 1, ℓ.cdf v = PhiGen v) :
    let M := (genAuction (n := 2) (by norm_num) (by norm_num) le_rfl ℓ).toMechanism
    let x : ℝ := 51 / 100 * (2 - 51 * (Real.log (51 / 50) / Real.log 2))
    loss 1 M (Measure.dirac (51 / 100)) = ((x : ℝ) : EReal) ∧ |x - 0.276916| < 1 / 10 ^ 6 ∧ 1 / 4 < x := by
  intro M x
  have hl := log_two_gt'
  have hv : (51 / 100 : ℝ) ∈ Set.Ioc (1 / 2 : ℝ) 1 := by constructor <;> norm_num
  have hx : 1 / 4 < x := by
    have h1 : Real.log (51 / 50) ≤ 1 / 50 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 51 / 50 by norm_num); linarith
    have h2 : Real.log (51 / 50) / Real.log 2 ≤ 1 / 50 / 0.69 := by
      refine div_le_div₀ (by norm_num) h1 (by norm_num) hl.le
    simp only [x]; norm_num at h2 ⊢; linarith
  refine ⟨?_, ?_, hx⟩
  · rw [gen_loss_dirac (by norm_num) (by norm_num) le_rfl ℓ hKP hv, hΦ _ hv, EReal.coe_eq_coe_iff]
    have h3 : Real.log 2 ≠ 0 := by linarith
    simp only [x]; unfold PhiGen
    norm_num; field_simp; ring
  · have h1 := abs_lt.1 log_51_50
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_two_lt_d9
    have h0 : 0 < Real.log 2 := by linarith
    have u1 : Real.log (51 / 50) / Real.log 2 < 0.02856917 := by
      rw [div_lt_iff₀ h0]; norm_num at h1 h2 ⊢; linarith [h1.2]
    have u2 : 0.02856914 < Real.log (51 / 50) / Real.log 2 := by
      rw [lt_div_iff₀ h0]; norm_num at h1 h3 ⊢; linarith [h1.1]
    simp only [x]; rw [abs_lt]; norm_num at u1 u2 ⊢; constructor <;> linarith

/-- Two bidders, one unit: `E|v₁-v₂| = 2∫F(1-F)`. -/
theorem abs_diff_formula {F : Measure ℝ} {a b : ℝ} (hab : a ≤ b) (hF : IsLaw a b F) :
    ∫ v, |v 0 - v 1| ∂(iid 2 F) = 2 * ∫ t in a..b, tail F t * (1 - tail F t) := by
  haveI := hF.prob
  have e : ∀ v : Fin 2 → ℝ, v ∈ box 2 a b → |v 0 - v 1| = 2 * topSum 1 v - topSum 2 v := by
    intro v hv
    have h1 := topSum_eq hab hv (k := 1) (by norm_num)
    have h2 := topSum_eq hab hv (k := 2) le_rfl
    have hint : ∀ y ∈ Set.Icc a b, y = a + ∫ t in a..b, (if t < y then (1 : ℝ) else 0) := fun y hy => by
      rw [integral_indicator_lt hab hy.2, max_eq_left (by linarith [hy.1])]; ring
    have iI : ∀ y, IntervalIntegrable (fun t => if t < y then (1 : ℝ) else 0) volume a b := fun y =>
      intervalIntegrable_ite_lt a b y
    have hcnt : ∀ t, cnt (Set.Ioi t) v = (if t < v 0 then 1 else 0) + (if t < v 1 then 1 else 0) := fun t => by
      classical
      unfold cnt; rw [Finset.card_filter, Fin.sum_univ_two]; simp only [Set.mem_Ioi]
    have e2 : topSum 2 v = v 0 + v 1 := by
      rw [h2]
      have : ∀ t, ((min (cnt (Set.Ioi t) v) 2 : ℕ) : ℝ) = (if t < v 0 then (1 : ℝ) else 0) + (if t < v 1 then (1 : ℝ) else 0) :=
        fun t => by rw [hcnt]; split_ifs <;> norm_num
      simp_rw [this]
      rw [intervalIntegral.integral_add (iI _) (iI _)]
      have a1 := hint _ (hv 0); have a2 := hint _ (hv 1)
      push_cast; linarith
    have e1 : topSum 1 v = max (v 0) (v 1) := by
      rw [h1]
      have hmx : max (v 0) (v 1) ∈ Set.Icc a b := ⟨(hv 0).1.trans (le_max_left _ _), max_le (hv 0).2 (hv 1).2⟩
      have : ∀ t, ((min (cnt (Set.Ioi t) v) 1 : ℕ) : ℝ) = (if t < max (v 0) (v 1) then (1 : ℝ) else 0) :=
        fun t => by
          rw [hcnt]
          by_cases h3 : t < v 0 <;> by_cases h4 : t < v 1 <;> simp [h3, h4]
      simp_rw [this]
      have a1 := hint _ hmx
      push_cast; linarith
    rw [e1, e2]
    rcases le_total (v 0) (v 1) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  rw [integral_congr_ae (hF.ae_box.mono e), integral_sub ((integrable_topSum hF (by norm_num)).const_mul 2)
    (integrable_topSum hF le_rfl), integral_const_mul]
  have f1 := Bench_eq hF hab (n := 2) (k := 1) (by norm_num)
  have f2 := Bench_eq hF hab (n := 2) (k := 2) le_rfl
  unfold Bench at f1 f2
  rw [f1, f2, ← intervalIntegral.integral_const_mul]
  have i1 := intervalIntegrable_comp_tail F (continuous_A (n := 2) (k := 1)) a b
  have i2 := intervalIntegrable_comp_tail F (continuous_A (n := 2) (k := 2)) a b
  have e3 : ∀ q, 2 * A 2 1 q - A 2 2 q = 2 * (q * (1 - q)) := fun q => by
    unfold A binE binP; simp [Finset.sum_range_succ]; ring
  have : ∫ t in a..b, 2 * (tail F t * (1 - tail F t)) =
      2 * (∫ t in a..b, A 2 1 (tail F t)) - ∫ t in a..b, A 2 2 (tail F t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i1.const_mul 2) i2]
    exact intervalIntegral.integral_congr fun t _ => (e3 _).symm
  rw [this]; push_cast; ring

/-- Ordinary second price guarantees regret `E|v₁-v₂| ≤ 1/4` on `[1/2,1]`. -/
theorem ordinary_quarter {F : Measure ℝ} (hF : IsLaw (1 / 2) 1 F) :
    loss 1 (vick 2 1 (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) (1 / 2)
      ⟨le_rfl, by norm_num⟩).toMechanism F = ((∫ v, |v 0 - v 1| ∂(iid 2 F) : ℝ) : EReal) ∧
    ∫ v, |v 0 - v 1| ∂(iid 2 F) ≤ 1 / 4 := by
  haveI := hF.prob
  have hab : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have cq : Continuous fun q : ℝ => q * (1 - q) := by fun_prop
  rw [abs_diff_formula hab hF]
  constructor
  · rw [loss_vick, EReal.coe_eq_coe_iff, Bench_eq hF hab (by norm_num)]
    · unfold RV
      rw [wtail_eq_one_of_le hF le_rfl, A_one (by norm_num), ← intervalIntegral.integral_const_mul]
      have i1 := intervalIntegrable_comp_tail F (continuous_A (n := 2) (k := 1)) (1 / 2) 1
      have i2 := intervalIntegrable_comp_tail F (continuous_C (n := 2) (k := 1)) (1 / 2) 1
      have : ∫ t in (1 / 2 : ℝ)..1, 2 * (tail F t * (1 - tail F t)) =
          (∫ t in (1 / 2 : ℝ)..1, A 2 1 (tail F t)) - ∫ t in (1 / 2 : ℝ)..1, C 2 1 (tail F t) := by
        rw [← intervalIntegral.integral_sub i1 i2]
        refine intervalIntegral.integral_congr fun t _ => ?_
        have := A_sub_C (n := 2) (k := 1) (tail F t)
        rw [D_single] at this; norm_num at this
        rw [this]; ring
      rw [this]; push_cast; ring
    · exact hF
  · have h1 : ∫ t in (1 / 2 : ℝ)..1, tail F t * (1 - tail F t) ≤ ∫ _t in (1 / 2 : ℝ)..1, (1 / 4 : ℝ) :=
      intervalIntegral.integral_mono_on hab (intervalIntegrable_comp_tail F cq _ _) (by simp) fun t _ => by
        nlinarith [sq_nonneg (tail F t - 1 / 2)]
    simp at h1; linarith

/-- Hence the proposed generous auction is not optimal among standard mechanisms at `a = 1/2`. -/
theorem generous_worse (ℓ : Lottery (1 / 2) 1) (hKP : ℓ.KP = 0)
    (hΦ : ∀ v ∈ Set.Ioc (1 / 2 : ℝ) 1, ℓ.cdf v = PhiGen v) :
    worstLoss 1 (vick 2 1 (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) (1 / 2)
      ⟨le_rfl, by norm_num⟩).toMechanism ≤ ((1 / 4 : ℝ) : EReal) ∧
    ((1 / 4 : ℝ) : EReal) < worstLoss 1 (genAuction (n := 2) (by norm_num) (by norm_num) le_rfl ℓ).toMechanism := by
  constructor
  · refine iSup₂_le fun F hF => ?_
    obtain ⟨h1, h2⟩ := ordinary_quarter hF
    rw [h1, EReal.coe_le_coe_iff]; exact h2
  · obtain ⟨h1, -, h2⟩ := generous_counterexample ℓ hKP hΦ
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 h2) (h1.symm.le.trans ?_)
    exact le_iSup₂ (f := fun F (_ : F ∈ Laws (1 / 2 : ℝ) 1) => loss 1 _ F) _
      (isLaw_dirac ⟨by norm_num, by norm_num⟩)

end RMUA
