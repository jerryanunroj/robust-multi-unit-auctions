import RobustMultiUnitAuctions.Priority

/-!
# Standard revenue at a known law (Appendix D.4)

`vq F a` is a quantile function of `F`. The benchmark is `n∫D v` (Appendix D.4), and for every measurable choice
`z(q)≤q` some standard auction earns at least `n∫(-D'(q)) z(q) v(z(q)) dq`.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a q : ℝ} {F : Measure ℝ}

/-- A nonincreasing quantile function of `F`; smaller quantiles are higher values. -/
noncomputable def vq (F : Measure ℝ) (a q : ℝ) : ℝ := a + ∫ t in a..1, if q < tail F t then (1 : ℝ) else 0

section
variable [IsProbabilityMeasure F]

theorem measurable_vq_ind : Measurable fun z : ℝ × ℝ => if z.1 < tail F z.2 then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_lt measurable_fst ((measurable_tail F).comp measurable_snd)) measurable_const
    measurable_const

theorem vq_int (q s t : ℝ) : IntervalIntegrable (fun t => if q < tail F t then (1 : ℝ) else 0) volume s t := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ (Eventually.of_forall fun t => ?_)
  · exact (measurable_vq_ind.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · beta_reduce; split_ifs <;> simp

theorem vq_antitone (ha1 : a ≤ 1) : Antitone (vq F a) := fun q q' h => by
  unfold vq
  have := intervalIntegral.integral_mono_on ha1 (vq_int (F := F) q' a 1) (vq_int q a 1) fun t _ => by
    by_cases h1 : q' < tail F t
    · rw [if_pos h1, if_pos (h.trans_lt h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  linarith

theorem measurable_vq (ha1 : a ≤ 1) : Measurable (vq F a) := (vq_antitone ha1).measurable

theorem vq_mem (ha1 : a ≤ 1) (q : ℝ) : vq F a q ∈ Set.Icc a 1 := by
  unfold vq
  constructor
  · refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg ha1 fun t _ => ?_)
    split_ifs <;> norm_num
  · have := intervalIntegral.integral_mono_on ha1 (vq_int (F := F) q a 1)
      (intervalIntegrable_const (c := (1 : ℝ))) fun t _ => by split_ifs <;> norm_num
    simp at this; linarith

/-- A report with grade above `1-z` is at least the quantile value `v(z)`. -/
theorem vq_le (ha1 : a ≤ 1) {t g z : ℝ} (ht : t ∈ Set.Icc a 1) (hg : g ≤ F.real (Iic t)) (hz : 1 - z < g) :
    vq F a z ≤ t := by
  unfold vq
  have h1 := intervalIntegral.integral_mono_on ha1 (vq_int (F := F) z a 1) (intervalIntegrable_ite_lt a 1 t)
    fun s _ => by
      by_cases h : s < t
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_neg h, if_neg]
        rw [not_lt]
        refine (tail_antitone F (not_lt.1 h)).trans ?_
        unfold tail
        rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; linarith
  rw [integral_indicator_lt ha1 ht.2, max_eq_left (by linarith [ht.1])] at h1
  linarith

end

/-- **The quantile form of the benchmark in Appendix D.4**: `Bench(F)=n∫_0^1 D(q)v(q)dq`. -/
theorem Bench_vq (hk : 1 ≤ k) (hkn : k ≤ n) (ha1 : a ≤ 1) (hF : IsLaw a 1 F) :
    IntervalIntegrable (fun q => D n k q * vq F a q) volume 0 1 ∧
    Bench n k F = n * ∫ q in (0 : ℝ)..1, D n k q * vq F a q := by
  haveI := hF.prob
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hDb : ∀ q ∈ Set.Ioc (0 : ℝ) 1, |D n k q| ≤ 1 := fun q hq => by
    rw [abs_of_nonneg (D_nonneg hq.1.le hq.2)]; exact D_le_one hq.1.le hq.2
  have hI : Integrable (fun z : ℝ × ℝ => D n k z.1 * if z.1 < tail F z.2 then (1 : ℝ) else 0)
      ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a 1))) := by
    refine Integrable.of_bound (C := 1)
      ((continuous_D.measurable.comp measurable_fst).mul measurable_vq_ind).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_one₀ (hDb _ hz) (abs_nonneg _) ?_
    split_ifs <;> simp
  have hswap := integral_integral_swap
    (f := fun q t => D n k q * if q < tail F t then (1 : ℝ) else 0) hI
  have hinner : ∀ t, ∫ q in Set.Ioc (0 : ℝ) 1, D n k q * (if q < tail F t then (1 : ℝ) else 0) =
      A n k (tail F t) / n := fun t => by
    have ht := tail_mem F t
    have h1 : ∫ q in (0 : ℝ)..tail F t, D n k q = A n k (tail F t) / n := by
      rw [eq_div_iff hn.ne', mul_comm, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hasDerivAt_A q)
          ((continuous_D.const_mul _).intervalIntegrable _ _), A_zero, sub_zero]
    rw [← h1, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo (y := tail F t)]
    have h2 : (fun q => D n k q * (if q < tail F t then (1 : ℝ) else 0)) =
        (Iio (tail F t)).indicator (D n k) := by
      ext q; unfold Set.indicator; simp only [Set.mem_Iio]; split_ifs <;> simp
    rw [h2, setIntegral_indicator measurableSet_Iio]
    congr 2
    ext q; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans ht.2⟩, h.2⟩⟩
  simp_rw [hinner] at hswap
  have i1 : IntervalIntegrable (fun q => D n k q * vq F a q) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.of_bound (C := max |a| 1)
      (continuous_D.measurable.mul (measurable_vq ha1)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hDb q hq)).trans ?_
    have := abs_le_max_abs_abs (vq_mem (F := F) ha1 q).1 (vq_mem (F := F) ha1 q).2
    simpa using this
  refine ⟨i1, ?_⟩
  have e1 : ∀ q, D n k q * vq F a q = D n k q * a +
      ∫ t in Set.Ioc a 1, D n k q * (if q < tail F t then (1 : ℝ) else 0) := fun q => by
    unfold vq
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ha1]; ring
  rw [Bench_eq hF ha1 hkn, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [e1]
  have i2 : Integrable (fun q => D n k q * a) (volume.restrict (Set.Ioc 0 1)) :=
    ((continuous_D (n := n) (k := k)).mul continuous_const).integrableOn_Ioc
  rw [integral_add i2 hI.integral_prod_left, hswap,
    integral_mul_const, integral_div, ← intervalIntegral.integral_of_le ha1,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h3 := n_mul_L (n := n) (k := k) hkn (hk.trans hkn) 0
  unfold L at h3; rw [A_zero, sub_zero] at h3
  rw [mul_add, mul_div_cancel₀ _ hn.ne', ← mul_assoc, h3]

/-- **Revenue at a known law.** -/
theorem known_revenue (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hF : IsLaw a 1 F) {z : ℝ → ℝ}
    (hz : Measurable z) (hz1 : ∀ q ∈ Set.Icc (0 : ℝ) 1, z q ∈ Set.Icc 0 q) :
    ∃ M : CoinMechanism n k a 1, M.ExPostTruthful ∧ M.toMechanism ∈ standard n k a 1 ∧
      ((n * ∫ q in (0 : ℝ)..1, dD n k q * (z q * vq F a (z q)) : ℝ) : EReal) ≤ Rev M.toMechanism F := by
  haveI := hF.prob
  set ρ : ℝ → ℝ := fun q => vq F a (z q)
  have hρ : Measurable ρ := (measurable_vq ha1).comp hz
  refine ⟨priAuction n k ha0 ha1 F hρ, pri_expost _ _ _, priAuction_standard ha0 ha1 hk hkn.le hρ, ?_⟩
  obtain ⟨hi, hR⟩ := Rev_pri (n := n) (k := k) ha0 ha1 hρ (F := F)
  rw [hR, EReal.coe_le_coe_iff]
  -- lower bound for one buyer as a function of the grades
  set H : Fin n → (Fin n → ℝ) → ℝ := fun i g =>
    if 1 - z (1 - Yr k g i) < g i then ρ (1 - Yr k g i) else 0
  have hY : ∀ i, Measurable fun g : Fin n → ℝ => 1 - Yr k g i := fun i => measurable_const.sub (measurable_Yr i)
  have hHm : ∀ i, Measurable (H i) := fun i =>
    Measurable.ite (measurableSet_lt (measurable_const.sub (hz.comp (hY i))) (measurable_pi_apply i))
      (hρ.comp (hY i)) measurable_const
  have hρ01 : ∀ q, ρ q ∈ Set.Icc (0 : ℝ) 1 := fun q => ⟨ha0.trans (vq_mem ha1 _).1, (vq_mem ha1 _).2⟩
  have hHI : ∀ i, Integrable (H i) (iid n u01) := fun i =>
    Integrable.of_bound (C := 1) (hHm i).aestronglyMeasurable (Eventually.of_forall fun g => by
      have := hρ01 (1 - Yr k g i)
      simp only [H]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
      · simp)
  have hpt : ∀ i, ∀ᵐ y ∂((iid n u01).prod (iid n F)),
      H i (gradeV F y.2 y.1) ≤ critPay a 1 (priWins F ρ k y.1) y.2 i := by
    intro i
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (isLaw_u01.ae_box (n := n)),
      Measure.quasiMeasurePreserving_snd.ae (hF.ae_box (n := n))] with y hU hv
    obtain ⟨U, v⟩ := y
    simp only at hU hv ⊢
    set g := gradeV F v U with hgdef
    have hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
      have := grade_mem F (v j) (hU j)
      exact ⟨measureReal_nonneg.trans this.1, this.2.trans measureReal_le_one⟩
    have hYm := Yr_mem (n := n) hk hkn.le hg i
    by_cases hc : 1 - z (1 - Yr k g i) < g i
    swap
    · simp only [H]; rw [if_neg hc]; exact (critPay_mem ha0 ha1 v i).1
    simp only [H]; rw [if_pos hc]
    have hzq := hz1 (1 - Yr k g i) ⟨by linarith [hYm.2], by linarith [hYm.1]⟩
    have hgi := grade_mem F (v i) (hU i)
    have hwin : priWins F ρ k U v i := by
      refine ⟨?_, vq_le ha1 (hv i) hgi.2 hc⟩
      have h1 : cnt (Ioi (Yr k g i)) (Function.update g i 0) < k := by
        by_contra hcon
        exact lt_irrefl _ ((lt_ordStat_iff _ hk hkn.le (Yr k g i)).2 (not_lt.1 hcon))
      refine lt_of_le_of_lt ?_ h1
      classical
      unfold above cnt
      refine Finset.card_le_card fun j hj => ?_
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hji : j ≠ i := by
        rcases hj.2 with h | h
        · rintro rfl; exact lt_irrefl _ h
        · exact h.2.1
      rw [Function.update_of_ne hji]
      have h2 : g i ≤ g j := by
        rcases hj.2 with h | ⟨h, -, h3⟩
        · exact hgi.2.trans ((measureReal_mono (Iic_subset_Iio.2 h)).trans (grade_mem F (v j) (hU j)).1)
        · simp only [hgdef, gradeV, grade]; rw [h]
          have := mul_le_mul_of_nonneg_right h3 (measureReal_nonneg (μ := F) (s := {v i})); linarith
      have h3 : Yr k g i < g i := by linarith [hzq.2]
      exact h3.trans_le h2
    unfold critPay
    rw [if_pos hwin]
    refine le_csInf ⟨v i, hv i, by rwa [Function.update_eq_self]⟩ fun t ht => ?_
    have := ht.2.2
    rw [Yr_gradeV_update, Function.update_self] at this
    exact this
  have hone : ∀ i, ∫ q in (0 : ℝ)..1, dD n k q * (z q * ρ q) ≤
      ∫ y, critPay a 1 (priWins F ρ k y.1) y.2 i ∂((iid n u01).prod (iid n F)) := by
    intro i
    have mp := gradeV_preserving (n := n) (F := F)
    refine le_trans (le_of_eq ?_) (integral_mono_ae (mp.integrable_comp_of_integrable (hHI i)) (hi i) (hpt i))
    have e1 : ∫ y, (H i ∘ fun y : (Fin n → ℝ) × (Fin n → ℝ) => gradeV F y.2 y.1) y ∂((iid n u01).prod (iid n F)) =
        ∫ g, H i g ∂(iid n u01) := by
      have h1 := integral_map (μ := (iid n u01).prod (iid n F)) mp.measurable.aemeasurable
        (f := H i) (hHm i).aestronglyMeasurable
      rw [mp.map_eq] at h1; exact h1.symm
    rw [e1, integral_update u01 (hHI i) i]
    have e2 : ∀ᵐ g ∂(iid n u01), ∫ t, H i (Function.update g i t) ∂u01 =
        (fun q => z q * ρ q) (1 - Yr k g i) := by
      filter_upwards [isLaw_u01.ae_box (n := n)] with g hg
      have hYm := Yr_mem (n := n) hk hkn.le hg i
      have hq : 1 - Yr k g i ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hYm.2], by linarith [hYm.1]⟩
      have hzq := hz1 _ hq
      simp only [H, Yr_update, Function.update_self]
      have e3 : (fun t => if 1 - z (1 - Yr k g i) < t then ρ (1 - Yr k g i) else 0) =
          (Ioi (1 - z (1 - Yr k g i))).indicator fun _ => ρ (1 - Yr k g i) := by
        ext t; simp [Set.indicator]
      rw [e3, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
        u01_Ioi ⟨by linarith [hzq.2, hq.2], by linarith [hzq.1]⟩]
      ring
    rw [integral_congr_ae e2]
    have hψ : Measurable fun q => z q * ρ q := hz.mul hρ
    have e4 := integral_map (μ := iid n u01) (hY i).aemeasurable (f := fun q => z q * ρ q) hψ.aestronglyMeasurable
    rw [← e4, map_Yr hk hkn i, integral_withDensity_eq_integral_toReal_smul
      (by have := (continuous_dD (n := n) (k := k)).measurable; fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    unfold u01
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
    beta_reduce
    rw [ENNReal.toReal_ofReal (dD_nonneg hq.1.le hq.2), smul_eq_mul]
  calc _ = ∑ _i : Fin n, ∫ q in (0 : ℝ)..1, dD n k q * (z q * ρ q) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hone i

end RMUA
