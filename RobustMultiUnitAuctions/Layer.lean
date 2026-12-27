import RobustMultiUnitAuctions.Pooling

/-!
# Lemma 3: the loss of a lottery as an integral over price levels

`lotLoss_eq` holds for *every* lottery and every law. `lemma3_layers` specializes it to a floor atom
plus densities, which is the statement in the paper.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam : ℝ}

/-! ### Weak and strict tails, identification of laws -/

section tails
variable (F : Measure ℝ) [IsProbabilityMeasure F]

theorem tail_eq_cdf (t : ℝ) : tail F t = 1 - ProbabilityTheory.cdf F t := by
  rw [ProbabilityTheory.cdf_eq_real, tail, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]

/-- The weak tail equals the strict tail except at countably many atoms. -/
theorem wtail_ae_eq_tail (ν : Measure ℝ) [NoAtoms ν] : ∀ᵐ t ∂ν, wtail F t = tail F t := by
  have hc : {t : ℝ | 0 < F {t}}.Countable := by
    have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := F) (As := fun t : ℝ => {t})
      (fun t => measurableSet_singleton t)
      (fun s t hst => by simpa [Function.onFun] using hst)
    exact this
  have h0 : ν {t : ℝ | 0 < F {t}} = 0 := hc.measure_zero ν
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) h0
  simp only [Set.mem_setOf_eq] at ht ⊢
  by_contra hcon
  have hz : F {t} = 0 := by simpa using hcon
  apply ht
  unfold wtail tail
  rw [← Set.Ioi_union_left (a := t), measureReal_union (by simp) (measurableSet_singleton t)]
  simp [measureReal_def, hz]

end tails

theorem tail_eq_one_of_lt {F : Measure ℝ} (hF : IsLaw a b F) {t : ℝ} (ht : t < a) :
    tail F t = 1 := by
  haveI := hF.prob
  have : F (Ioi t) = 1 := by
    rw [prob_compl_eq_zero_iff measurableSet_Ioi |>.symm]
    refine measure_mono_null (fun s hs => ?_) hF.supp
    simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt, Set.mem_Icc, not_and_or, not_le] at hs ⊢
    left; linarith
  simp [tail, measureReal_def, this]

theorem wtail_eq_one_of_le {F : Measure ℝ} (hF : IsLaw a b F) {t : ℝ} (ht : t ≤ a) :
    wtail F t = 1 := by
  haveI := hF.prob
  have : F (Ici t) = 1 := by
    rw [prob_compl_eq_zero_iff measurableSet_Ici |>.symm]
    refine measure_mono_null (fun s hs => ?_) hF.supp
    simp only [Set.mem_compl_iff, Set.mem_Ici, not_le, Set.mem_Icc, not_and_or] at hs ⊢
    left; linarith
  simp [wtail, measureReal_def, this]

theorem tail_eq_zero_of_ge {F : Measure ℝ} (hF : IsLaw a b F) {t : ℝ} (ht : b ≤ t) :
    tail F t = 0 := by
  have : F (Ioi t) = 0 := by
    refine measure_mono_null (fun s hs => ?_) hF.supp
    simp only [Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Icc, not_and_or, not_le] at hs ⊢
    right; linarith
  simp [tail, measureReal_def, this]

/-- Two laws whose strict tails agree almost everywhere on `(a,b)` coincide. -/
theorem law_ext_ae {F F' : Measure ℝ} (hF : IsLaw a b F) (hF' : IsLaw a b F')
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), tail F t = tail F' t) : F = F' := by
  haveI := hF.prob
  haveI := hF'.prob
  refine Measure.eq_of_cdf F F' (StieltjesFunction.ext fun t => ?_)
  have key : tail F t = tail F' t := by
    rcases lt_or_ge t a with h1 | h1
    · rw [tail_eq_one_of_lt hF h1, tail_eq_one_of_lt hF' h1]
    rcases le_or_gt b t with h2 | h2
    · rw [tail_eq_zero_of_ge hF h2, tail_eq_zero_of_ge hF' h2]
    have hr : ∀ G : Measure ℝ, IsProbabilityMeasure G → Tendsto (tail G) (𝓝[>] t) (𝓝 (tail G t)) := by
      intro G _
      have := ((ProbabilityTheory.cdf G).right_continuous t).tendsto
      have h3 := (this.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)).const_sub 1
      rw [← tail_eq_cdf G t] at h3
      exact h3.congr fun s => (tail_eq_cdf G s).symm
    have h4 := (hr F inferInstance).sub (hr F' inferInstance)
    have h5 : ∃ᶠ s in 𝓝[>] t, tail F s - tail F' s = 0 := by
      rw [frequently_iff]
      intro U hU
      obtain ⟨e, he, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h2).1 hU
      have he' : t < min e b := lt_min he h2
      have h6 : volume (Set.Ioo t (min e b)) ≠ 0 := by
        rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
      by_contra hcon
      push Not at hcon
      apply h6
      have h7 : volume.restrict (Set.Ioo a b) {s | ¬ tail F s = tail F' s} = 0 := h
      rw [Measure.restrict_apply'  measurableSet_Ioo] at h7
      refine measure_mono_null (fun s hs => ?_) h7
      exact ⟨fun h8 => hcon s (hsub ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩) (sub_eq_zero.2 h8),
        h1.trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have h8 : tail F t - tail F' t = 0 := by
      by_contra hne
      have := h4.eventually_ne hne
      exact h5 (this.mono fun s hs => hs)
    linarith
  rw [tail_eq_cdf, tail_eq_cdf] at key
  linarith

/-! ### The general layer formula -/

/-- Exchange of a threshold average and a price integral. -/
theorem integral_tail_integral {K : Measure ℝ} [IsFiniteMeasure K]
    (hK : ∀ᵐ s ∂K, s ∈ Set.Icc a b) {f : ℝ → ℝ} (hm : Measurable f) {B : ℝ}
    (hB : ∀ t, |f t| ≤ B) (hab : a ≤ b) :
    ∫ s, (∫ t in s..b, f t) ∂K = ∫ t in a..b, K.real (Iic t) * f t := by
  have h1 : ∀ᵐ s ∂K, (∫ t in s..b, f t) =
      ∫ t in Set.Icc a b, (if s ≤ t then (1 : ℝ) else 0) * f t := by
    filter_upwards [hK] with s hs
    rw [intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    congr 1; ext t
    by_cases h1 : t ∈ Set.Icc s b
    · have h2 : t ∈ Set.Icc a b := ⟨hs.1.trans h1.1, h1.2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, if_pos h1.1, one_mul]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : t ∈ Set.Icc a b
      · have : ¬ s ≤ t := fun h => h1 ⟨h, h2.2⟩
        rw [Set.indicator_of_mem h2, if_neg this, zero_mul]
      · rw [Set.indicator_of_notMem h2]
  rw [integral_congr_ae h1]
  have hint : Integrable (fun p : ℝ × ℝ => (if p.1 ≤ p.2 then (1 : ℝ) else 0) * f p.2)
      (K.prod (volume.restrict (Set.Icc a b))) := by
    refine Integrable.of_bound (C := B) ?_ (Eventually.of_forall fun p => ?_)
    · exact ((Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
        measurable_const).mul (hm.comp measurable_snd)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      split_ifs
      · simpa using hB p.2
      · simpa using (abs_nonneg _).trans (hB p.2)
  rw [integral_integral_swap (f := fun s t => (if s ≤ t then (1 : ℝ) else 0) * f t) hint,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  beta_reduce
  rw [integral_mul_const]
  congr 1
  rw [show (fun s => if s ≤ t then (1 : ℝ) else 0) = (Iic t).indicator (fun _ => 1) by
    ext s; simp [Set.indicator], integral_indicator_const _ measurableSet_Iic]
  simp

theorem exists_bound {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ B, 0 ≤ B ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1, |g q| ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hg.continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩), hM⟩

/-- `s ↦ (s-c) g(P(v≥s))` is integrable under a lottery. -/
theorem integrable_wtail_comp {K : Measure ℝ} [IsFiniteMeasure K] (hK : ∀ᵐ s ∂K, s ∈ Set.Icc a b)
    (F : Measure ℝ) [IsProbabilityMeasure F] {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    Integrable (fun s => (s - c) * g (wtail F s)) K := by
  obtain ⟨B, hB0, hB⟩ := exists_bound hg
  refine Integrable.of_bound (C := max |a - c| |b - c| * B) ?_ ?_
  · exact ((measurable_id.sub_const c).mul
      (hg.measurable.comp (measurable_wtail F))).aestronglyMeasurable
  · filter_upwards [hK] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_le_max_abs_abs (by linarith [hs.1]) (by linarith [hs.2]))
      (hB _ (wtail_mem F s)) (abs_nonneg _) (by positivity)

theorem bdd_comp_tail (F : Measure ℝ) [IsProbabilityMeasure F] {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ B, 0 ≤ B ∧ ∀ t, |g (tail F t)| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_bound hg
  exact ⟨B, hB0, fun t => hB _ (tail_mem F t)⟩

theorem integrable_tail_integral {K : Measure ℝ} [IsFiniteMeasure K]
    (hK : ∀ᵐ s ∂K, s ∈ Set.Icc a b) (F : Measure ℝ) [IsProbabilityMeasure F] :
    Integrable (fun s => ∫ t in s..b, C n k (tail F t)) K := by
  obtain ⟨B, hB0, hB⟩ := bdd_comp_tail F (continuous_C (n := n) (k := k))
  have hii := fun p q => intervalIntegrable_comp_tail F (continuous_C (n := n) (k := k)) p q
  refine Integrable.of_bound (C := B * (b - a)) ?_ ?_
  · have hc : Continuous fun s => ∫ t in s..b, C n k (tail F t) := by
      have h1 := intervalIntegral.continuous_primitive (μ := volume) hii b
      have h2 : (fun s => ∫ t in s..b, C n k (tail F t)) =
          fun s => -∫ t in b..s, C n k (tail F t) := by
        ext s; rw [intervalIntegral.integral_symm]
      rw [h2]; exact h1.neg
    exact hc.aestronglyMeasurable
  · filter_upwards [hK] with s hs
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := b)
      (f := fun t => C n k (tail F t)) (C := B) fun z _ => hB z
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hB0)
    rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]

/-- The loss of an arbitrary lottery against an arbitrary law, organized by price level. -/
theorem lotLoss_eq (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b) {F : Measure ℝ}
    (hF : IsLaw a b F) :
    lotLoss n k a b lam ℓ F = k * a * (lam - ℓ.KP.real univ)
      + (∫ t in a..b, (lam * A n k (tail F t) - ℓ.cdf t * C n k (tail F t)))
      - (∫ s, s * A n k (wtail F s) ∂ℓ.KV)
      - ∫ s, (s - a) * AP n k (wtail F s) ∂ℓ.KP := by
  haveI := hF.prob
  obtain ⟨B, hB0, hB⟩ := bdd_comp_tail F (continuous_C (n := n) (k := k))
  have hCm : Measurable fun t => C n k (tail F t) := continuous_C.measurable.comp (measurable_tail F)
  have iV := integrable_tail_integral (n := n) (k := k) ℓ.suppV F
  have iP := integrable_tail_integral (n := n) (k := k) ℓ.suppP F
  have jV : Integrable (fun s => s * A n k (wtail F s)) ℓ.KV := by
    simpa using integrable_wtail_comp ℓ.suppV F (continuous_A (n := n) (k := k)) 0
  have jP := integrable_wtail_comp ℓ.suppP F (continuous_AP (n := n) (k := k)) a
  have eV : ∫ s, RV n k b F s ∂ℓ.KV = (∫ s, s * A n k (wtail F s) ∂ℓ.KV) +
      ∫ t in a..b, ℓ.KV.real (Iic t) * C n k (tail F t) := by
    unfold RV; rw [integral_add jV iV, integral_tail_integral ℓ.suppV hCm hB hab]
  have eP : ∫ s, RP n k a b F s ∂ℓ.KP = k * a * ℓ.KP.real univ +
      (∫ s, (s - a) * AP n k (wtail F s) ∂ℓ.KP) +
      ∫ t in a..b, ℓ.KP.real (Iic t) * C n k (tail F t) := by
    unfold RP
    have h1 : Integrable (fun s => (k : ℝ) * a + (s - a) * AP n k (wtail F s)) ℓ.KP :=
      (integrable_const _).add jP
    rw [integral_add h1 iP, integral_add (integrable_const _) jP,
      integral_tail_integral ℓ.suppP hCm hB hab]
    simp [mul_comm]
  have hcdf : ∀ t, ℓ.cdf t = ℓ.KV.real (Iic t) + ℓ.KP.real (Iic t) := fun t => by
    unfold Lottery.cdf; rw [measureReal_add_apply]
  have hiK : ∀ K : Measure ℝ, IsFiniteMeasure K →
      IntervalIntegrable (fun t => K.real (Iic t) * C n k (tail F t)) volume a b := by
    intro K _
    refine (intervalIntegrable_const (c := K.real univ * B)).mono_fun ?_ (Eventually.of_forall fun t => ?_)
    · have : Monotone fun t => K.real (Iic t) := fun s t h => measureReal_mono (Iic_subset_Iic.2 h)
      exact (this.measurable.mul hCm).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ ((hB t).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
      exact abs_le_abs_of_nonneg measureReal_nonneg (measureReal_mono (subset_univ _))
  have h2 : (∫ t in a..b, (lam * A n k (tail F t) - ℓ.cdf t * C n k (tail F t))) =
      lam * (∫ t in a..b, A n k (tail F t)) - (∫ t in a..b, ℓ.KV.real (Iic t) * C n k (tail F t))
        - ∫ t in a..b, ℓ.KP.real (Iic t) * C n k (tail F t) := by
    simp_rw [hcdf, add_mul, ← sub_sub]
    have h3 := (intervalIntegrable_comp_tail F (continuous_A (n := n) (k := k)) a b).const_mul lam
    rw [intervalIntegral.integral_sub (h3.sub (hiK _ inferInstance)) (hiK _ inferInstance),
      intervalIntegral.integral_sub h3 (hiK _ inferInstance), intervalIntegral.integral_const_mul]
  unfold lotLoss
  rw [Bench_eq hF hab hkn, eV, eP, h2]; ring

/-! ### Lotteries with densities -/

/-- `ℓ` puts probability `β` on `Vick(a)` and otherwise has densities `gV`, `gP`. -/
structure Lottery.HasDensities (ℓ : Lottery a b) (β : ℝ) (gV gP : ℝ → ℝ) : Prop where
  β_nonneg : 0 ≤ β
  mV : Measurable gV
  mP : Measurable gP
  nnV : ∀ t, 0 ≤ gV t
  nnP : ∀ t, 0 ≤ gP t
  iV : IntegrableOn gV (Set.Ioo a b)
  iP : IntegrableOn gP (Set.Ioo a b)
  eqV : ℓ.KV = ENNReal.ofReal β • Measure.dirac a +
    (volume.restrict (Set.Ioo a b)).withDensity fun t => ENNReal.ofReal (gV t)
  eqP : ℓ.KP = (volume.restrict (Set.Ioo a b)).withDensity fun t => ENNReal.ofReal (gP t)

theorem integral_dens_part {g : ℝ → ℝ} (hm : Measurable g) (hg : ∀ t, 0 ≤ g t) (φ : ℝ → ℝ) :
    ∫ s, φ s ∂((volume.restrict (Set.Ioo a b)).withDensity fun t => ENNReal.ofReal (g t)) =
      ∫ s in Set.Ioo a b, g s * φ s := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [ENNReal.toReal_ofReal (hg t)]

theorem real_dens_part {g : ℝ → ℝ} (hm : Measurable g) (hg : ∀ t, 0 ≤ g t)
    (hi : IntegrableOn g (Set.Ioo a b)) {S : Set ℝ} (hS : MeasurableSet S) :
    ((volume.restrict (Set.Ioo a b)).withDensity fun t => ENNReal.ofReal (g t)).real S =
      ∫ t in Set.Ioo a b ∩ S, g t := by
  rw [measureReal_def, withDensity_apply _ hS, Measure.restrict_restrict hS, Set.inter_comm,
    ← ofReal_integral_eq_lintegral_ofReal (hi.mono_set inter_subset_left)
      (Eventually.of_forall hg),
    ENNReal.toReal_ofReal (integral_nonneg hg)]

theorem isFinite_dens_part {g : ℝ → ℝ} (hi : IntegrableOn g (Set.Ioo a b)) :
    IsFiniteMeasure ((volume.restrict (Set.Ioo a b)).withDensity fun t => ENNReal.ofReal (g t)) :=
  isFiniteMeasure_withDensity_ofReal hi.2

namespace Lottery.HasDensities
variable {ℓ : Lottery a b} {β : ℝ} {gV gP : ℝ → ℝ} (H : ℓ.HasDensities β gV gP)
include H

/-- The CDF of the threshold. -/
theorem cdf_eq {t : ℝ} (ht : t ∈ Set.Ico a b) : ℓ.cdf t = β + ∫ s in a..t, (gV s + gP s) := by
  haveI := isFinite_dens_part H.iV
  haveI := isFinite_dens_part H.iP
  have hset : Set.Ioo a b ∩ Iic t = Set.Ioc a t := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans_lt ht.2⟩, h2⟩
  have hsub : Set.Ioc a t ⊆ Set.Ioo a b := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  haveI : IsFiniteMeasure (ENNReal.ofReal β • Measure.dirac a : Measure ℝ) :=
    Measure.smul_finite _ (by simp)
  unfold Lottery.cdf
  rw [H.eqV, H.eqP, measureReal_add_apply, measureReal_add_apply,
    real_dens_part H.mV H.nnV H.iV measurableSet_Iic, real_dens_part H.mP H.nnP H.iP measurableSet_Iic,
    hset, intervalIntegral.integral_of_le ht.1,
    integral_add (H.iV.mono_set hsub) (H.iP.mono_set hsub), measureReal_def, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic]
  simp [ht.1, ENNReal.toReal_ofReal H.β_nonneg]; ring

/-- `π = ∫ g_P`, the probability of the pooling format. -/
theorem mass_P (hab : a ≤ b) : ℓ.KP.real univ = ∫ t in a..b, gP t := by
  rw [H.eqP, real_dens_part H.mP H.nnP H.iP MeasurableSet.univ, Set.inter_univ,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- **Lemma 3, equation (10).** -/
theorem layers (hab : a ≤ b) (hkn : k ≤ n) {F : Measure ℝ} (hF : IsLaw a b F) :
    lotLoss n k a b lam ℓ F = k * a * (lam - β - ∫ t in a..b, gP t) +
      ∫ t in a..b, ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t) := by
  haveI := hF.prob
  haveI := isFinite_dens_part H.iV
  have haI : IntegrableOn (fun t => t * gV t * A n k (tail F t)) (Set.Ioo a b) := by
    obtain ⟨B, hB0, hB⟩ := bdd_comp_tail F (continuous_A (n := n) (k := k))
    have h1 : IntegrableOn (fun t => gV t * (max |a| |b| * B)) (Set.Ioo a b) := H.iV.mul_const _
    refine Integrable.mono h1 ((measurable_id.mul H.mV).mul
      (continuous_A.measurable.comp (measurable_tail F))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [Real.norm_eq_abs, abs_mul]
    have h2 : |t| * |A n k (tail F t)| ≤ max |a| |b| * B :=
      mul_le_mul (abs_le_max_abs_abs ht.1.le ht.2.le) (hB t) (abs_nonneg _) (by positivity)
    have h3 : |max (|a|) (|b|)| = max |a| |b| := abs_of_nonneg (by positivity)
    rw [h3, abs_of_nonneg hB0]
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (gV t))]
  have hpI : IntegrableOn (fun t => (t - a) * gP t * AP n k (tail F t)) (Set.Ioo a b) := by
    obtain ⟨B, hB0, hB⟩ := bdd_comp_tail F (continuous_AP (n := n) (k := k))
    have h1 : IntegrableOn (fun t => gP t * ((b - a) * B)) (Set.Ioo a b) := H.iP.mul_const _
    refine Integrable.mono h1 (((measurable_id.sub_const a).mul H.mP).mul
      (continuous_AP.measurable.comp (measurable_tail F))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [Real.norm_eq_abs, abs_mul]
    have h2 : |t - a| * |AP n k (tail F t)| ≤ (b - a) * B :=
      mul_le_mul (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]) (hB t)
        (abs_nonneg _) (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ b - a), abs_of_nonneg hB0]
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (gP t))]
  have eV : ∫ s, s * A n k (wtail F s) ∂ℓ.KV = β * (a * k) +
      ∫ t in a..b, t * gV t * A n k (tail F t) := by
    have hint : Integrable (fun s => s * A n k (wtail F s)) ℓ.KV := by
      simpa using integrable_wtail_comp ℓ.suppV F (continuous_A (n := n) (k := k)) 0
    rw [H.eqV] at hint ⊢
    have hsm : StronglyMeasurable fun s => s * A n k (wtail F s) :=
      (measurable_id.mul (continuous_A.measurable.comp (measurable_wtail F))).stronglyMeasurable
    rw [integral_add_measure hint.left_of_add_measure hint.right_of_add_measure,
      integral_smul_measure, integral_dirac' _ _ hsm,
      integral_dens_part H.mV H.nnV, wtail_eq_one_of_le hF le_rfl, A_one hkn,
      ENNReal.toReal_ofReal H.β_nonneg, smul_eq_mul, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    congr 1
    refine integral_congr_ae ((wtail_ae_eq_tail F _).mono fun t ht => ?_)
    beta_reduce; rw [ht]; ring
  have eP : ∫ s, (s - a) * AP n k (wtail F s) ∂ℓ.KP =
      ∫ t in a..b, (t - a) * gP t * AP n k (tail F t) := by
    rw [H.eqP, integral_dens_part H.mP H.nnP, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ((wtail_ae_eq_tail F _).mono fun t ht => ?_)
    beta_reduce; rw [ht]; ring
  have h0 : IntervalIntegrable (fun t => lam * A n k (tail F t) - ℓ.cdf t * C n k (tail F t))
      volume a b := by
    refine ((intervalIntegrable_comp_tail F (continuous_A (n := n) (k := k)) a b).const_mul lam).sub ?_
    obtain ⟨B, hB0, hB⟩ := bdd_comp_tail F (continuous_C (n := n) (k := k))
    refine (intervalIntegrable_const (c := B)).mono_fun ?_ (Eventually.of_forall fun t => ?_)
    · have : Monotone ℓ.cdf := fun s t h => measureReal_mono (Iic_subset_Iic.2 h)
      exact (this.measurable.mul (continuous_C.measurable.comp (measurable_tail F))).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_mul]
      have h1 : |ℓ.cdf t| ≤ 1 := by
        unfold Lottery.cdf
        rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
      nlinarith [hB t, abs_nonneg (C n k (tail F t)), le_abs_self B]
  have h1 : IntervalIntegrable (fun t => t * gV t * A n k (tail F t)) volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have h2 : IntervalIntegrable (fun t => (t - a) * gP t * AP n k (tail F t)) volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  rw [lotLoss_eq hab hkn ℓ hF, eV, eP, H.mass_P hab]
  have h3 : ∫ t in a..b, ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t) =
      (∫ t in a..b, (lam * A n k (tail F t) - ℓ.cdf t * C n k (tail F t))) -
      (∫ t in a..b, t * gV t * A n k (tail F t)) -
      ∫ t in a..b, (t - a) * gP t * AP n k (tail F t) := by
    rw [← intervalIntegral.integral_sub h0 h1, ← intervalIntegral.integral_sub (h0.sub h1) h2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [ell]; ring
  rw [h3]; ring

theorem intervalIntegrable_ell (hab : a ≤ b) (F : Measure ℝ) [IsProbabilityMeasure F] :
    IntervalIntegrable (fun t => ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t))
      volume a b := by
  have hcm : Monotone ℓ.cdf := fun s t h => measureReal_mono (Iic_subset_Iic.2 h)
  have hm : Measurable fun t => ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t) := by
    have := measurable_tail F
    have h1 := H.mV
    have h2 := H.mP
    have h3 := hcm.measurable
    unfold ell
    exact (((measurable_const.sub (measurable_id.mul h1)).mul (continuous_A.measurable.comp this)).sub
      (((measurable_id.sub_const a).mul h2).mul (continuous_AP.measurable.comp this))).sub
      (h3.mul (continuous_C.measurable.comp this))
  obtain ⟨BA, hA0, hA⟩ := bdd_comp_tail F (continuous_A (n := n) (k := k))
  obtain ⟨BP, hP0, hP⟩ := bdd_comp_tail F (continuous_AP (n := n) (k := k))
  obtain ⟨BC, hC0, hC⟩ := bdd_comp_tail F (continuous_C (n := n) (k := k))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hdom : IntegrableOn (fun t => (|lam| * BA + BC) + gV t * (max |a| |b| * BA) +
      gP t * ((b - a) * BP)) (Set.Ioo a b) :=
    ((integrableOn_const (by simp)).add (H.iV.mul_const _)).add (H.iP.mul_const _)
  refine Integrable.mono' hdom hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1 : |ℓ.cdf t| ≤ 1 := by
    unfold Lottery.cdf
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have h2 : |t| ≤ max |a| |b| := abs_le_max_abs_abs ht.1.le ht.2.le
  have h3 : |t - a| ≤ b - a := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have hgV := H.nnV t
  have hgP := H.nnP t
  unfold ell
  rw [Real.norm_eq_abs]
  have e1 : |(lam - t * gV t) * A n k (tail F t)| ≤ |lam| * BA + gV t * (max |a| |b| * BA) := by
    rw [abs_mul]
    have : |lam - t * gV t| ≤ |lam| + max |a| |b| * gV t := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hgV]
      linarith [mul_le_mul_of_nonneg_right h2 hgV]
    calc _ ≤ (|lam| + max |a| |b| * gV t) * BA :=
          mul_le_mul this (hA t) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e2 : |(t - a) * gP t * AP n k (tail F t)| ≤ gP t * ((b - a) * BP) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hgP]
    calc _ ≤ ((b - a) * gP t) * BP :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 hgP) (hP t) (abs_nonneg _)
            (mul_nonneg (by linarith) hgP)
      _ = _ := by ring
  have e3 : |ℓ.cdf t * C n k (tail F t)| ≤ BC := by
    rw [abs_mul]; nlinarith [hC t, abs_nonneg (C n k (tail F t))]
  calc _ ≤ |(lam - t * gV t) * A n k (tail F t)| + |(t - a) * gP t * AP n k (tail F t)| +
        |ℓ.cdf t * C n k (tail F t)| := by
        refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith

/-- If at almost every price level the tail of `F₀` is the unique maximizer of the integrand, then
`F₀` is the unique worst law. -/
theorem worst_of_pointwise (hab : a ≤ b) (hkn : k ≤ n) {F₀ : Measure ℝ} (hF₀ : IsLaw a b F₀)
    (hmax : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ tail F₀ t →
      ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) q <
        ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F₀ t))
    {F : Measure ℝ} (hF : IsLaw a b F) :
    lotLoss n k a b lam ℓ F ≤ lotLoss n k a b lam ℓ F₀ ∧
      (lotLoss n k a b lam ℓ F = lotLoss n k a b lam ℓ F₀ → F = F₀) := by
  haveI := hF.prob
  haveI := hF₀.prob
  have hconv : ∀ f : ℝ → ℝ, ∫ t in a..b, f t = ∫ t in Set.Ioo a b, f t := fun f => by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  rw [H.layers hab hkn hF, H.layers hab hkn hF₀, hconv (fun t => ell n k lam _ _ _ (tail F t)),
    hconv (fun t => ell n k lam _ _ _ (tail F₀ t))]
  have i1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1
    (H.intervalIntegrable_ell (n := n) (k := k) (lam := lam) hab F)
  have i2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1
    (H.intervalIntegrable_ell (n := n) (k := k) (lam := lam) hab F₀)
  have hle : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t) ≤
        ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F₀ t) := by
    filter_upwards [hmax] with t ht
    by_cases h : tail F t = tail F₀ t
    · rw [h]
    · exact (ht _ (tail_mem F t) h).le
  refine ⟨by linarith [integral_mono_ae i1 i2 hle], fun heq => ?_⟩
  refine law_ext_ae hF hF₀ ?_
  have h0 := (integral_eq_iff_of_ae_le i1 i2 hle).1 (by linarith)
  filter_upwards [h0, hmax] with t h1 h2
  by_contra hne
  exact (h2 _ (tail_mem F t) hne).ne h1

end Lottery.HasDensities

end RMUA
