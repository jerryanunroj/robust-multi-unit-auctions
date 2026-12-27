import RobustMultiUnitAuctions.Proposition6

/-!
# Enough units for everyone (the case `k=n` of Proposition A-1, and Section 3.2)

Here `k=n`. The random price has CDF `K(t)=1+λ log t` on `[x,1]`, with `x=max{a,e^{-1/λ}}`.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam α q x p s t : ℝ}

/-! ### The averages for `k=n` -/

theorem D_full (hn : 1 ≤ n) (q : ℝ) : D n n q = 1 := by
  unfold D
  rw [binE_congr (g := fun _ => 1) (fun j hj => if_pos (by omega)), binE_const]

theorem C_full (q : ℝ) : C n n q = 0 := by
  unfold C
  rw [binE_congr (g := fun _ => 0) (fun j hj => if_neg (by omega)), binE_const, mul_zero]

theorem A_full (hn : 1 ≤ n) (q : ℝ) : A n n q = n * q := by
  have := A_sub_C (n := n) (k := n) q
  rw [C_full, D_full hn] at this; linarith

theorem I_full (hn : 1 ≤ n) (h0 : 0 < q) : I n n q = -Real.log q := by
  unfold I
  simp_rw [D_full hn]
  rw [integral_one_div_of_pos h0 one_pos, one_div, Real.log_inv]

theorem RV_full (hn : 1 ≤ n) (F : Measure ℝ) (s : ℝ) : RV n n 1 F s = n * (s * wtail F s) := by
  unfold RV; simp_rw [C_full, A_full hn]; simp; ring

theorem Bench_full (hn : 1 ≤ n) {F : Measure ℝ} (hF : IsLaw a 1 F) (ha1 : a ≤ 1) :
    Bench n n F = n * (a + ∫ t in a..1, tail F t) := by
  rw [Bench_eq hF ha1 le_rfl]
  simp_rw [A_full hn]
  rw [intervalIntegral.integral_const_mul]; ring

/-- **The standard restriction is vacuous** for `k=n`. -/
theorem standard_full (hn : 1 ≤ n) : standard n n a b = univ := by
  refine eq_univ_of_forall fun M v _ i hi => ?_
  rw [lt_ordStat_iff _ hn le_rfl] at hi
  have h1 : cnt (Ioi (v i)) v < n := by
    classical
    unfold cnt
    calc _ < #(Finset.univ : Finset (Fin n)) := Finset.card_lt_card
          (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ i, by simp⟩)
      _ = n := by simp
  omega

/-! ### The random price -/

/-- The law of the posted price: an atom `1+λ log x` at `x` and density `λ/t` on `(x,1)`. -/
noncomputable def priceLaw (lam x : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 + lam * Real.log x) • Measure.dirac x +
    (volume.restrict (Set.Ioo x 1)).withDensity fun t => ENNReal.ofReal (lam / t)

/-- `x=max{a,e^{-1/λ}}`. -/
noncomputable def xFull (lam a : ℝ) : ℝ := max a (Real.exp (-1 / lam))

theorem xFull_mem (hlam : 0 < lam) (ha1 : a < 1) :
    0 < xFull lam a ∧ xFull lam a < 1 ∧ a ≤ xFull lam a ∧ 0 ≤ 1 + lam * Real.log (xFull lam a) := by
  have h1 : Real.exp (-1 / lam) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by norm_num) hlam)
  have h0 : 0 < xFull lam a := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨h0, max_lt ha1 h1, le_max_left _ _, ?_⟩
  have h2 : -1 / lam ≤ Real.log (xFull lam a) := (Real.le_log_iff_exp_le h0).2 (le_max_right _ _)
  rw [div_le_iff₀ hlam] at h2; linarith

section price
variable (hx : 0 < x) (hx1 : x < 1) (hlam : 0 < lam) (hK : 0 ≤ 1 + lam * Real.log x)
include hx hx1 hlam hK

theorem density_int : IntegrableOn (fun t => lam / t) (Set.Ioo x 1) := by
  have : ContinuousOn (fun t => lam / t) (Set.Icc x 1) :=
    continuousOn_const.div continuousOn_id fun t ht => (hx.trans_le ht.1).ne'
  exact this.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Integration against the price law. -/
theorem integral_priceLaw {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ t ∈ Set.Icc x 1, |f t| ≤ M) :
    Integrable f (priceLaw lam x) ∧
      ∫ t, f t ∂(priceLaw lam x) = (1 + lam * Real.log x) * f x + ∫ t in x..1, lam / t * f t := by
  have hmd : Measurable fun t : ℝ => ENNReal.ofReal (lam / t) := by fun_prop
  have h0 : ∀ᵐ t ∂(volume.restrict (Set.Ioo x 1)), ENNReal.ofReal (lam / t) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioo x 1)),
      (ENNReal.ofReal (lam / t)).toReal • f t = lam / t * f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [ENNReal.toReal_ofReal (div_pos hlam (hx.trans ht.1)).le, smul_eq_mul]
  have i2 : IntegrableOn (fun t => lam / t * f t) (Set.Ioo x 1) := by
    refine (density_int hx hx1 hlam hK).mul_bdd (c := M) hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hM t ⟨ht.1.le, ht.2.le⟩
  have j1 : Integrable f (ENNReal.ofReal (1 + lam * Real.log x) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have j2 : Integrable f ((volume.restrict (Set.Ioo x 1)).withDensity fun t => ENNReal.ofReal (lam / t)) := by
    rw [integrable_withDensity_iff_integrable_smul' hmd h0]
    exact i2.congr (hpt.mono fun t ht => ht.symm)
  refine ⟨j1.add_measure j2, ?_⟩
  unfold priceLaw
  rw [integral_add_measure j1 j2, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hK, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hmd h0, integral_congr_ae hpt,
    intervalIntegral.integral_of_le hx1.le, integral_Ioc_eq_integral_Ioo]

theorem integral_density (ht : t ∈ Set.Icc x 1) : ∫ s in x..t, lam / s = lam * (Real.log t - Real.log x) := by
  have h2 : ∀ s : ℝ, lam / s = lam * s⁻¹ := fun s => div_eq_mul_inv _ _
  simp_rw [h2]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx (hx.trans_le ht.1),
    Real.log_div (hx.trans_le ht.1).ne' hx.ne']

theorem priceLaw_prob : IsProbabilityMeasure (priceLaw lam x) := by
  refine ⟨?_⟩
  have h1 : ∫⁻ t in Set.Ioo x 1, ENNReal.ofReal (lam / t) = ENNReal.ofReal (-(lam * Real.log x)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (density_int hx hx1 hlam hK)]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx1.le,
        integral_density hx hx1 hlam hK ⟨hx1.le, le_rfl⟩, Real.log_one]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (div_pos hlam (hx.trans ht.1)).le
  have h2 : 0 ≤ -(lam * Real.log x) := by
    have := mul_neg_of_pos_of_neg hlam (Real.log_neg hx hx1); linarith
  unfold priceLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1, ← ENNReal.ofReal_add hK h2]
  simp

theorem priceLaw_supp (ha : a ≤ x) : priceLaw lam x (Set.Icc a 1)ᶜ = 0 := by
  unfold priceLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl]
  have h1 : (volume.restrict (Set.Ioo x 1)).withDensity (fun t => ENNReal.ofReal (lam / t)) (Set.Icc a 1)ᶜ = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    have : (Set.Icc a 1)ᶜ ∩ Set.Ioo x 1 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false]
      exact fun h => h.1 ⟨ha.trans h.2.1.le, h.2.2.le⟩
    rw [this, measure_empty]
  rw [h1]; simp [ha, hx1.le]

/-- The random price as a reserve lottery. -/
noncomputable def priceLottery (ha : a ≤ x) : Lottery a 1 where
  KV := priceLaw lam x
  KP := 0
  prob := by rw [add_zero]; exact priceLaw_prob hx hx1 hlam hK
  supp := by rw [add_zero]; exact priceLaw_supp hx hx1 hlam hK ha

/-- The CDF of the random price for `k=n` (Section 3.2). -/
theorem priceLottery_cdf (ha : a ≤ x) :
    (∀ t < x, (priceLottery hx hx1 hlam hK ha).cdf t = 0) ∧
    ∀ t ∈ Set.Icc x 1, (priceLottery hx hx1 hlam hK ha).cdf t = 1 + lam * Real.log t := by
  have e : ∀ t, (priceLottery hx hx1 hlam hK ha).cdf t =
      (1 + lam * Real.log x) * (Iic t).indicator (fun _ => (1 : ℝ)) x +
        ∫ s in x..1, lam / s * (Iic t).indicator (fun _ => (1 : ℝ)) s := fun t => by
    have h1 := (integral_priceLaw hx hx1 hlam hK (f := (Iic t).indicator fun _ => (1 : ℝ))
      (measurable_const.indicator measurableSet_Iic) (M := 1) fun s _ => by
        unfold Set.indicator; split_ifs <;> simp).2
    rw [← h1, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
    unfold Lottery.cdf priceLottery; rw [add_zero]
  constructor
  · intro t ht
    rw [e, Set.indicator_of_notMem (by simpa using ht), mul_zero, zero_add]
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro s hs
      rw [uIcc_of_le hx1.le] at hs
      beta_reduce
      rw [Set.indicator_of_notMem (by simpa using ht.trans_le hs.1), mul_zero]
  · intro t ht
    rw [e, Set.indicator_of_mem (by simpa using ht.1), mul_one]
    have h2 : ∫ s in x..1, lam / s * (Iic t).indicator (fun _ => (1 : ℝ)) s = ∫ s in x..t, lam / s := by
      rw [intervalIntegral.integral_of_le hx1.le, intervalIntegral.integral_of_le ht.1]
      have h3 : (fun s => lam / s * (Iic t).indicator (fun _ => (1 : ℝ)) s) =
          (Iic t).indicator fun s => lam / s := by
        ext s; unfold Set.indicator; split_ifs <;> simp
      rw [h3, setIntegral_indicator measurableSet_Iic]
      congr 2
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [h2, integral_density hx hx1 hlam hK ht]; ring

/-- Loss of the random price against any law. -/
theorem lotLoss_price (hn : 1 ≤ n) (ha0 : 0 ≤ a) (ha : a ≤ x) {F : Measure ℝ} (hF : IsLaw a 1 F) :
    lotLoss n n a 1 lam (priceLottery hx hx1 hlam hK ha) F =
      n * (lam * (a + ∫ t in a..x, tail F t) - (1 + lam * Real.log x) * (x * wtail F x)) := by
  haveI := hF.prob
  rw [lotLoss_reserve _ rfl, Bench_full hn hF (ha.trans hx1.le)]
  have h1 := (integral_priceLaw hx hx1 hlam hK (f := fun s => RV n n 1 F s)
    (by simp_rw [RV_full hn]; exact (measurable_id.mul (measurable_wtail F)).const_mul _) (M := n) fun s hs => by
      have h2 := wtail_mem F s
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : s * wtail F s ≤ 1 := mul_le_one₀ hs.2 h2.1 h2.2
      have h4 : 0 ≤ s * wtail F s := mul_nonneg (hx.le.trans hs.1) h2.1
      beta_reduce
      rw [RV_full hn, abs_of_nonneg (mul_nonneg h0 h4)]
      exact mul_le_of_le_one_right h0 h3).2
  have h2 : ∫ t in x..1, lam / t * RV n n 1 F t = n * lam * ∫ t in x..1, tail F t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [wtail_ae_eq_tail F volume] with t ht hmem
    rw [uIoc_of_le hx1.le] at hmem
    have : t ≠ 0 := (hx.trans hmem.1).ne'
    rw [RV_full hn, ht]; field_simp
  change _ - ∫ s, RV n n 1 F s ∂(priceLaw lam x) = _
  rw [h1, h2, RV_full hn]
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_tail F (g := id) continuous_id a x) (intervalIntegrable_comp_tail F (g := id) continuous_id x 1)
  simp only [id] at h3
  rw [← h3]; ring

end price

/-! ### The value for `k=n` -/

/-- The value (A-6) for `k=n`. -/
noncomputable def Vfull (n : ℕ) (lam a : ℝ) : ℝ :=
  n * xFull lam a * (lam - 1 - lam * Real.log (xFull lam a))

/-- A law on `[a,1]` is concentrated on `[x,1]` iff its strict tail is one almost everywhere on `(a,x)`. -/
theorem supp_of_integral_tail {F : Measure ℝ} (hF : IsLaw a 1 F) (ha : a ≤ x)
    (h : ∫ t in a..x, tail F t = x - a) : F (Set.Iio x) = 0 := by
  haveI := hF.prob
  rcases eq_or_lt_of_le ha with h1 | h1
  · rw [← h1]
    exact measure_mono_null (fun t ht => fun h2 => absurd h2.1 (not_le.2 ht)) hF.supp
  have h2 : ∀ᵐ t ∂(volume.restrict (Set.Ioc a x)), tail F t = 1 := by
    have i1 := (intervalIntegrable_comp_tail F (g := id) continuous_id a x)
    have := (integral_eq_iff_of_ae_le (μ := volume.restrict (Set.Ioc a x)) (f := tail F) (g := fun _ => (1 : ℝ))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1 i1) (integrable_const _)
      (Eventually.of_forall fun t => tail_le_one F t)).1 (by
        rw [← intervalIntegral.integral_of_le ha, h]; simp [ha])
    exact this
  have h3 : ∀ t < x, tail F t = 1 := by
    intro t ht
    have hne : (volume.restrict (Set.Ioc a x)) (Set.Ioo (max t a) x) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo]
      have : Set.Ioo (max t a) x ∩ Set.Ioc a x = Set.Ioo (max t a) x :=
        inter_eq_left.2 fun s hs => ⟨(le_max_right _ _).trans_lt hs.1, hs.2.le⟩
      rw [this, Real.volume_Ioo]
      simp [ht, h1]
    obtain ⟨s, hs, hs'⟩ := ((frequently_ae_mem_iff.2 hne).and_eventually h2).exists
    exact le_antisymm (tail_le_one F t) (hs' ▸ tail_antitone F ((le_max_left _ _).trans hs.1.le))
  obtain ⟨u, hu, hu1, hul⟩ := exists_seq_strictMono_tendsto x
  have hU : Set.Iio x = ⋃ m, Set.Iic (u m) := by
    ext t; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
    exact ⟨fun ht => ((hul.eventually (lt_mem_nhds ht)).exists).imp fun _ h => h.le, fun ⟨m, hm⟩ => hm.trans_lt (hu1 m)⟩
  rw [hU, measure_iUnion_null_iff]
  intro m
  have := h3 (u m) (hu1 m)
  unfold tail at this
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at this
  exact (measureReal_eq_zero_iff).1 (by linarith)

theorem erLaw_mean_full (hn : 1 ≤ n) (hx : 0 < x) (hx1 : x ≤ 1) (ha : a ≤ x) :
    Bench n n (erLaw x 0) = n * (x * (1 - Real.log x)) := by
  rw [Bench_erLaw (a := a) hx hx1 one_pos le_rfl (by unfold erU; linarith)]
  unfold W; rw [A_full hn, I_full hn hx]; ring

section value
variable (hn : 1 ≤ n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
include hn hlam ha0 ha1

theorem psi_full : psi n n lam (xFull lam a) 0 = Vfull n lam a := by
  unfold psi W Vfull; rw [A_full hn, I_full hn (xFull_mem hlam ha1).1]; ring

/-- **Section 3.2, the optimal random price.** The same random price for all buyers attains the
unrestricted value, its worst laws are exactly those concentrated on `[x,1]`, and the equal-revenue law
starting at `x` bounds every seller. -/
theorem full_supply :
    let x := xFull lam a
    let M := (lotteryAuction ha0 ha1.le (le_refl n) (priceLottery (a := a) (xFull_mem hlam ha1).1
      (xFull_mem hlam ha1).2.1 hlam (xFull_mem hlam ha1).2.2.2 (xFull_mem hlam ha1).2.2.1)).toMechanism
    let V : EReal := ((Vfull n lam a : ℝ) : EReal)
    M ∈ randReserve n n a 1 ∧ IsLaw a 1 (erLaw x 0) ∧
    (∀ F ∈ Laws a 1, loss lam M F ≤ V) ∧
    (∀ F ∈ Laws a 1, loss lam M F = V ↔ F (Set.Iio x) = 0) ∧
    (∀ M' : Mechanism n n a 1, V ≤ loss lam M' (erLaw x 0)) ∧
    (∀ M' : Mechanism n n a 1, Rev M' (erLaw x 0) ≤ ((n * x : ℝ) : EReal)) ∧
    Bench n n (erLaw x 0) = n * (x * (1 - Real.log x)) ∧
    value lam (univ : Set (Mechanism n n a 1)) = V ∧ value lam (standard n n a 1) = V ∧
    value lam (randReserve n n a 1) = V ∧ IsOptimal lam univ M := by
  intro x M V
  obtain ⟨hx, hx1, hdx, hK⟩ := xFull_mem hlam ha1
  have hmem : M ∈ randReserve n n a 1 := ⟨ha0, ha1.le, le_rfl, _, rfl, rfl⟩
  have hlaw : IsLaw a 1 (erLaw x 0) := isLaw_erLaw hx hx1.le one_pos (by unfold erU; linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ F ∈ Laws a 1, lotLoss n n a 1 lam (priceLottery hx hx1 hlam hK hdx) F ≤ Vfull n lam a ∧
      (lotLoss n n a 1 lam (priceLottery hx hx1 hlam hK hdx) F = Vfull n lam a ↔ F (Set.Iio x) = 0) := by
    intro F hF
    haveI := hF.prob
    rw [lotLoss_price hx hx1 hlam hK hn ha0 hdx hF]
    have hint : ∫ t in a..x, tail F t ≤ x - a := by
      calc _ ≤ ∫ _t in a..x, (1 : ℝ) := intervalIntegral.integral_mono_on hdx
            (intervalIntegrable_comp_tail F (g := id) continuous_id a x) (by simp) fun t _ => tail_le_one F t
        _ = _ := by simp
    have hfull : F (Set.Iio x) = 0 → (∫ t in a..x, tail F t = x - a) ∧ wtail F x = 1 := by
      intro h0
      have hw : wtail F x = 1 := by
        unfold wtail
        rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_def, h0]; simp
      refine ⟨?_, hw⟩
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ))]
      · simp
      · have hne : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]
        filter_upwards [hne] with t ht hmem
        rw [uIoc_of_le hdx] at hmem
        exact le_antisymm (tail_le_one F t) (hw ▸ measureReal_mono
          fun s hs => (lt_of_le_of_ne hmem.2 ht).trans_le hs)
    rcases eq_or_lt_of_le hdx with h1 | h1
    · -- the price starts at the floor: constant loss
      have h0 : F (Set.Iio x) = 0 := supp_of_integral_tail hF hdx (by
        change ∫ t in a..(xFull lam a), tail F t = xFull lam a - a; rw [← h1]; simp)
      obtain ⟨e1, e2⟩ := hfull h0
      have e : n * (lam * (a + ∫ t in a..x, tail F t) - (1 + lam * Real.log x) * (x * wtail F x)) = Vfull n lam a := by
        rw [e1, e2]; unfold Vfull; ring
      exact ⟨e.le, ⟨fun _ => h0, fun _ => e⟩⟩
    · -- `x=e^{-1/λ}`: no atom
      have hxe : x = Real.exp (-1 / lam) := by
        rcases max_choice a (Real.exp (-1 / lam)) with h2 | h2
        · exact absurd (show x = a from h2) h1.ne'
        · exact h2
      have hlog : 1 + lam * Real.log x = 0 := by rw [hxe, Real.log_exp]; field_simp; ring
      have hV : Vfull n lam a = n * (lam * x) := by
        have : lam * Real.log x = -1 := by linarith
        change (n : ℝ) * x * (lam - 1 - lam * Real.log x) = _; rw [this]; ring
      rw [hlog, zero_mul, sub_zero, hV]
      constructor
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hlam.le) hn0.le
      · constructor
        · intro h
          have := mul_left_cancel₀ hlam.ne' (mul_left_cancel₀ hn0.ne' h)
          exact supp_of_integral_tail hF hdx (by linarith)
        · intro h; rw [(hfull h).1]; ring
  have h1 : ∀ F ∈ Laws a 1, loss lam M F ≤ V := fun F hF => by
    rw [loss_lottery ha0 ha1.le le_rfl _ lam hF, EReal.coe_le_coe_iff]; exact (key F hF).1
  have h2 : ∀ M' : Mechanism n n a 1, V ≤ loss lam M' (erLaw x 0) := fun M' => by
    have := psi_le_loss M' le_rfl ha0 hx hx1.le le_rfl one_pos (by unfold erU; linarith : a ≤ erU x 0) lam
    rwa [psi_full hn hlam ha0 ha1] at this
  have hBench := erLaw_mean_full (a := a) hn hx hx1.le hdx
  have hs := fun (𝓒 : Set (Mechanism n n a 1)) (hM : M ∈ 𝓒) => saddle_value hM hlaw h1 fun M' _ => h2 M'
  refine ⟨hmem, hlaw, h1, fun F hF => ?_, h2, fun M' => ?_, hBench, (hs univ (mem_univ _)).1,
    (hs _ (randReserve_subset hn hmem)).1, (hs _ hmem).1, (hs univ (mem_univ _)).2.2.1⟩
  · rw [loss_lottery ha0 ha1.le le_rfl _ lam hF, EReal.coe_eq_coe_iff]; exact (key F hF).2
  · refine (M'.Rev_le ha1.le ha0 hlaw).trans (EReal.coe_le_coe_iff.2 ?_)
    have := M'.revR_erLaw_le ha0 hx hx1.le one_pos (by unfold erU; linarith : a ≤ erU x 0) ha1.le
    rw [A_full hn] at this
    linarith

end value

end RMUA
