import RobustMultiUnitAuctions.Lottery
import RobustMultiUnitAuctions.Envelope

/-!
# Shifted equal-revenue laws and the revenue bound (Lemma 1)
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a x c : ℝ}

/-- Expectation of a primitive: `∫ (∫_d^t ξ) dF(t) = ∫_d^1 ξ(z) P(v>z) dz`. -/
theorem integral_primitive {a b : ℝ} {F : Measure ℝ} (hF : IsLaw a b F) {ξ : ℝ → ℝ}
    (hm : Measurable ξ) {B : ℝ} (hB : ∀ z ∈ Set.Icc a b, |ξ z| ≤ B) (hab : a ≤ b) :
    ∫ t, (∫ z in a..t, ξ z) ∂F = ∫ z in a..b, ξ z * tail F z := by
  haveI := hF.prob
  have h1 : ∀ᵐ t ∂F, (∫ z in a..t, ξ z) =
      ∫ z in Set.Ioc a b, (if z < t then (1 : ℝ) else 0) * ξ z := by
    filter_upwards [hF.ae_mem] with t ht
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioc]
    congr 1; ext z
    by_cases h1 : z ∈ Set.Ioo a t
    · have h2 : z ∈ Set.Ioc a b := ⟨h1.1, h1.2.le.trans ht.2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, if_pos h1.2, one_mul]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : z ∈ Set.Ioc a b
      · have : ¬ z < t := fun h => h1 ⟨h2.1, h⟩
        rw [Set.indicator_of_mem h2, if_neg this, zero_mul]
      · rw [Set.indicator_of_notMem h2]
  rw [integral_congr_ae h1]
  have hint : Integrable (fun p : ℝ × ℝ => (if p.2 < p.1 then (1 : ℝ) else 0) * ξ p.2)
      (F.prod (volume.restrict (Set.Ioc a b))) := by
    refine Integrable.of_bound (C := B) ?_ ?_
    · exact ((Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
        measurable_const).mul (hm.comp measurable_snd)).aestronglyMeasurable
    · have : ∀ᵐ p ∂(F.prod (volume.restrict (Set.Ioc a b))), p.2 ∈ Set.Ioc a b :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [this] with p hp
      have h3 := hB p.2 ⟨hp.1.le, hp.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      split_ifs
      · simpa using h3
      · simpa using (abs_nonneg _).trans h3
  rw [integral_integral_swap (f := fun t z => (if z < t then (1 : ℝ) else 0) * ξ z) hint,
    intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
  beta_reduce
  rw [integral_mul_const, mul_comm]
  congr 1
  rw [show (fun t => if z < t then (1 : ℝ) else 0) = (Ioi z).indicator (fun _ => 1) by
    ext t; simp [Set.indicator], integral_indicator_const _ measurableSet_Ioi]
  simp [tail]

/-! ### Integrals of `A` and `C` along the tail `κ/(t-c)` -/

theorem hasDerivAt_ratio {κ c t : ℝ} (ht : c < t) :
    HasDerivAt (fun t => κ / (t - c)) (-(κ / (t - c)) / (t - c)) t := by
  have h : t - c ≠ 0 := (sub_pos.2 ht).ne'
  refine ((hasDerivAt_const t κ).div ((hasDerivAt_id t).sub_const c) h).congr_deriv ?_
  simp only [id]; field_simp; ring

theorem integral_C_ratio {κ s b : ℝ} (hs : c < s) (hsb : s ≤ b) :
    ∫ t in s..b, C n k (κ / (t - c)) =
      (b - c) * A n k (κ / (b - c)) - (s - c) * A n k (κ / (s - c)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (t - c) * A n k (κ / (t - c))) (fun t ht => ?_) ?_
  · rw [uIcc_of_le hsb] at ht
    have hct : c < t := hs.trans_le ht.1
    have h : t - c ≠ 0 := (sub_pos.2 hct).ne'
    refine (((hasDerivAt_id t).sub_const c).mul
      ((hasDerivAt_A _).comp t (hasDerivAt_ratio (κ := κ) hct))).congr_deriv ?_
    have := A_sub_C (n := n) (k := k) (κ / (t - c))
    simp only [id, Function.comp]
    field_simp at this ⊢
    linear_combination this
  · refine ContinuousOn.intervalIntegrable (continuous_C.comp_continuousOn ?_)
    refine continuousOn_const.div (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le hsb] at ht
    exact (sub_pos.2 (hs.trans_le ht.1)).ne'

theorem integral_A_ratio {κ s b : ℝ} (hκ : 0 < κ) (hs : c < s) (hsb : s ≤ b) :
    ∫ t in s..b, A n k (κ / (t - c)) =
      (b - c) * A n k (κ / (b - c)) + n * κ * I n k (κ / (b - c))
        - ((s - c) * A n k (κ / (s - c)) + n * κ * I n k (κ / (s - c))) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (t - c) * A n k (κ / (t - c)) + n * κ * I n k (κ / (t - c)))
    (fun t ht => ?_) ?_
  · rw [uIcc_of_le hsb] at ht
    have hct : c < t := hs.trans_le ht.1
    have h : t - c ≠ 0 := (sub_pos.2 hct).ne'
    refine ((((hasDerivAt_id t).sub_const c).mul
      ((hasDerivAt_A _).comp t (hasDerivAt_ratio (κ := κ) hct))).add
      (((hasDerivAt_I (div_pos hκ (sub_pos.2 hct))).comp t
        (hasDerivAt_ratio (κ := κ) hct)).const_mul (n * κ))).congr_deriv ?_
    simp only [id, Function.comp]
    field_simp; ring
  · refine ContinuousOn.intervalIntegrable (continuous_A.comp_continuousOn ?_)
    refine continuousOn_const.div (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le hsb] at ht
    exact (sub_pos.2 (hs.trans_le ht.1)).ne'

/-! ### The law -/

/-- The lower end `u=c+(1-c)x` of the continuous part. -/
def erU (x c : ℝ) : ℝ := c + (1 - c) * x

/-- The shifted equal-revenue law (3) with atom `x` at one and shift `c`: an atom `x` at one and
density `(u-c)/(t-c)^2` on `(u,1)`. -/
noncomputable def erLaw (x c : ℝ) : Measure ℝ :=
  ENNReal.ofReal x • Measure.dirac 1 +
    (volume.restrict (Set.Ioo (erU x c) 1)).withDensity
      fun t => ENNReal.ofReal ((1 - c) * x / (t - c) ^ 2)

section erLaw
variable (hx : 0 < x) (hx1 : x ≤ 1) (hc : c < 1)
include hx hc

theorem c_lt_erU : c < erU x c := by unfold erU; nlinarith [mul_pos (sub_pos.2 hc) hx]

include hx1 in
omit hx in
theorem erU_le_one : erU x c ≤ 1 := by unfold erU; nlinarith

theorem dens_pos {t : ℝ} (ht : erU x c ≤ t) : 0 < (1 - c) * x / (t - c) ^ 2 :=
  div_pos (mul_pos (sub_pos.2 hc) hx) (pow_pos (sub_pos.2 ((c_lt_erU hx hc).trans_le ht)) 2)

theorem dens_continuousOn : ContinuousOn (fun t => (1 - c) * x / (t - c) ^ 2)
    (Set.Ici (erU x c)) := by
  refine continuousOn_const.div (by fun_prop) fun t ht => ?_
  exact (pow_pos (sub_pos.2 ((c_lt_erU hx hc).trans_le ht)) 2).ne'

theorem integral_dens {s b : ℝ} (hs : erU x c ≤ s) (hsb : s ≤ b) :
    ∫ t in s..b, (1 - c) * x / (t - c) ^ 2 = (1 - c) * x / (s - c) - (1 - c) * x / (b - c) := by
  have hcs := (c_lt_erU hx hc).trans_le hs
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := b)
    (f := fun t => -((1 - c) * x / (t - c))) (f' := fun t => (1 - c) * x / (t - c) ^ 2)
    (fun t ht => ?_) ?_
  · rw [this]; ring
  · rw [uIcc_of_le hsb] at ht
    have hct : c < t := hcs.trans_le ht.1
    have h : t - c ≠ 0 := (sub_pos.2 hct).ne'
    refine (hasDerivAt_ratio (κ := (1 - c) * x) hct).neg.congr_deriv ?_
    field_simp
  · refine ((dens_continuousOn hx hc).mono fun t ht => ?_).intervalIntegrable
    rw [uIcc_of_le hsb] at ht; exact hs.trans ht.1

/-- Integration against the law. -/
theorem integral_erLaw {φ : ℝ → ℝ} (hm : Measurable φ)
    (hi : IntervalIntegrable (fun t => (1 - c) * x / (t - c) ^ 2 * φ t) volume (erU x c) 1)
    (hu : erU x c ≤ 1) :
    ∫ t, φ t ∂(erLaw x c) = x * φ 1 + ∫ t in (erU x c)..1, (1 - c) * x / (t - c) ^ 2 * φ t := by
  have hmd : Measurable fun t => ENNReal.ofReal ((1 - c) * x / (t - c) ^ 2) := by fun_prop
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)),
      (ENNReal.ofReal ((1 - c) * x / (t - c) ^ 2)).toReal • φ t =
        (1 - c) * x / (t - c) ^ 2 * φ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [ENNReal.toReal_ofReal (dens_pos hx hc ht.1.le).le, smul_eq_mul]
  have hi' : IntegrableOn (fun t => (1 - c) * x / (t - c) ^ 2 * φ t) (Set.Ioo (erU x c) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).1 hi).mono_set Ioo_subset_Ioc_self
  unfold erLaw
  rw [integral_add_measure, integral_smul_measure, integral_dirac' _ _ hm.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hmd (by simp), integral_congr_ae hnn,
    intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo,
    ENNReal.toReal_ofReal hx.le, smul_eq_mul]
  · exact ((integrable_dirac' hm.stronglyMeasurable (by simp)).smul_measure (by simp))
  · rw [integrable_withDensity_iff_integrable_smul' hmd (by simp)]
    exact (integrable_congr hnn).2 hi'

theorem integral_erLaw_of_bdd {φ : ℝ → ℝ} (hm : Measurable φ) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (erU x c) 1, |φ t| ≤ B) (hu : erU x c ≤ 1) :
    ∫ t, φ t ∂(erLaw x c) = x * φ 1 + ∫ t in (erU x c)..1, (1 - c) * x / (t - c) ^ 2 * φ t := by
  refine integral_erLaw hx hc hm ?_ hu
  have h1 : IntervalIntegrable (fun t => (1 - c) * x / (t - c) ^ 2) volume (erU x c) 1 := by
    refine ((dens_continuousOn hx hc).mono fun t ht => ?_).intervalIntegrable
    rw [uIcc_of_le hu] at ht; exact ht.1
  refine (h1.mul_const B).mono_fun (by fun_prop) ?_
  rw [uIoc_of_le hu]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (hB t ⟨ht.1.le, ht.2⟩).trans (le_abs_self B)

include hx1

theorem erLaw_univ : erLaw x c Set.univ = 1 := by
  have hu := erU_le_one (c := c) hx1 hc
  unfold erLaw
  rw [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hu, integral_dens hx hc le_rfl hu,
    ← ENNReal.ofReal_add hx.le]
  · have h1 : (1 - c) ≠ 0 := (sub_pos.2 hc).ne'
    have h2 : erU x c - c = (1 - c) * x := by unfold erU; ring
    rw [h2, div_self (mul_ne_zero h1 hx.ne'), mul_div_cancel_left₀ _ h1]; simp
  · have h1 : (1 - c) ≠ 0 := (sub_pos.2 hc).ne'
    have h2 : erU x c - c = (1 - c) * x := by unfold erU; ring
    rw [h2, div_self (mul_ne_zero h1 hx.ne'), mul_div_cancel_left₀ _ h1]; linarith
  · exact ((dens_continuousOn hx hc).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (dens_pos hx hc ht.1.le).le

theorem isLaw_erLaw (ha : a ≤ erU x c) : IsLaw a 1 (erLaw x c) := by
  have hu := erU_le_one (c := c) hx1 hc
  refine ⟨⟨erLaw_univ hx hx1 hc⟩, ?_⟩
  unfold erLaw
  have h1 : (1 : ℝ) ∈ Set.Icc a 1 := ⟨ha.trans hu, le_rfl⟩
  rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
    withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl]
  have : (Set.Icc a 1)ᶜ ∩ Set.Ioo (erU x c) 1 = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioo,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨h2, h3⟩; exact h2 ⟨ha.trans h3.1.le, h3.2.le⟩
  rw [this]; simp [h1]

theorem integral_indicator_erLaw {S : Set ℝ} (hS : MeasurableSet S) : (erLaw x c).real S =
    x * S.indicator (fun _ => 1) 1 +
      ∫ t in (erU x c)..1, (1 - c) * x / (t - c) ^ 2 * S.indicator (fun _ => 1) t := by
  haveI : IsProbabilityMeasure (erLaw x c) := ⟨erLaw_univ hx hx1 hc⟩
  rw [← integral_erLaw_of_bdd hx hc (B := 1) (measurable_const.indicator hS) (fun t _ => ?_)
    (erU_le_one hx1 hc), integral_indicator_const _ hS, smul_eq_mul, mul_one]
  by_cases h : t ∈ S <;> simp [h]

/-- The strict tail of the law; this is (3). -/
theorem tail_erLaw (t : ℝ) :
    tail (erLaw x c) t = if t < 1 then (1 - c) * x / (max t (erU x c) - c) else 0 := by
  have hu := erU_le_one (c := c) hx1 hc
  have h1c : (1 - c) ≠ 0 := (sub_pos.2 hc).ne'
  unfold tail
  rw [integral_indicator_erLaw hx hx1 hc measurableSet_Ioi]
  split_ifs with h
  · set m := max t (erU x c)
    have hm1 : m ≤ 1 := max_le h.le hu
    have hum : erU x c ≤ m := le_max_right _ _
    have e1 : ∫ z in (erU x c)..m, (1 - c) * x / (z - c) ^ 2 * (Ioi t).indicator (fun _ => 1) z = 0 := by
      rw [intervalIntegral.integral_of_le hum]
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
      have : ¬ t < z := by
        rcases le_total t (erU x c) with h2 | h2
        · have : m = erU x c := max_eq_right h2
          rw [this] at hz; exact absurd hz.1 (not_lt.2 hz.2)
        · have : m = t := max_eq_left h2
          rw [this] at hz; exact not_lt.2 hz.2
      simp [this]
    have e2 : ∫ z in m..1, (1 - c) * x / (z - c) ^ 2 * (Ioi t).indicator (fun _ => 1) z =
        ∫ z in m..1, (1 - c) * x / (z - c) ^ 2 := by
      rw [intervalIntegral.integral_of_le hm1, intervalIntegral.integral_of_le hm1]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      have : t < z := (le_max_left _ _).trans_lt hz.1
      simp [this]
    have hint : ∀ p q, erU x c ≤ p → p ≤ q → IntervalIntegrable (fun z => (1 - c) * x / (z - c) ^ 2 *
        (Ioi t).indicator (fun _ => 1) z) volume p q := by
      intro p q hp hpq
      have h1 : IntervalIntegrable (fun t => (1 - c) * x / (t - c) ^ 2) volume p q := by
        refine ((dens_continuousOn hx hc).mono fun t ht => ?_).intervalIntegrable
        rw [uIcc_of_le hpq] at ht; exact hp.trans ht.1
      refine h1.mono_fun ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact ((by fun_prop : Measurable fun z => (1 - c) * x / (z - c) ^ 2).mul
          (measurable_const.indicator measurableSet_Ioi)).aestronglyMeasurable
      · beta_reduce
        rw [norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        by_cases h : t < z <;> simp [h]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _ le_rfl hum) (hint _ _ hum hm1),
      e1, e2, integral_dens hx hc hum hm1, mul_div_cancel_left₀ _ h1c]
    simp [h]
  · have : ∫ z in (erU x c)..1, (1 - c) * x / (z - c) ^ 2 * (Ioi t).indicator (fun _ => 1) z = 0 := by
      rw [intervalIntegral.integral_of_le hu]
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
      have : ¬ t < z := by linarith [hz.2, not_lt.1 h]
      simp [this]
    rw [this]; simp [h]

theorem tail_erLaw_low {t : ℝ} (ht : t ≤ erU x c) (h1 : t < 1) : tail (erLaw x c) t = 1 := by
  rw [tail_erLaw hx hx1 hc, if_pos h1, max_eq_right ht]
  have h2 : erU x c - c = (1 - c) * x := by unfold erU; ring
  rw [h2, div_self (mul_ne_zero (sub_pos.2 hc).ne' hx.ne')]

theorem tail_erLaw_high {t : ℝ} (ht : erU x c ≤ t) (h1 : t < 1) :
    tail (erLaw x c) t = (1 - c) * x / (t - c) := by
  rw [tail_erLaw hx hx1 hc, if_pos h1, max_eq_left ht]

theorem erLaw_atom : (erLaw x c).real {1} = x := by
  rw [integral_indicator_erLaw hx hx1 hc (measurableSet_singleton 1)]
  have : ∫ t in (erU x c)..1, (1 - c) * x / (t - c) ^ 2 * ({1} : Set ℝ).indicator (fun _ => 1) t = 0 := by
    rw [intervalIntegral.integral_of_le (erU_le_one hx1 hc), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    simp [hz.2.ne]
  rw [this]; simp

/-- First-best revenue under the law (Lemma 1, first claim). -/
theorem Bench_erLaw (hkn : k ≤ n) (ha : a ≤ erU x c) :
    Bench n k (erLaw x c) = c * k + (1 - c) * W n k x := by
  have hu := erU_le_one (c := c) hx1 hc
  have hcu := c_lt_erU hx hc
  have ha1 := ha.trans hu
  have h1c : (1 - c) ≠ 0 := (sub_pos.2 hc).ne'
  have hF := isLaw_erLaw hx hx1 hc ha
  haveI := hF.prob
  have h2 : erU x c - c = (1 - c) * x := by unfold erU; ring
  rw [Bench_eq hF ha1 hkn, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_tail _ continuous_A a (erU x c))
    (intervalIntegrable_comp_tail _ continuous_A (erU x c) 1)]
  have e1 : ∫ t in a..(erU x c), A n k (tail (erLaw x c) t) = (erU x c - a) * k := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (k : ℝ))]
    · simp
    · rw [uIoc_of_le ha]
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
      rw [tail_erLaw_low hx hx1 hc ht.2 (lt_of_le_of_ne (ht.2.trans hu) ht1), A_one hkn]
  have e2 : ∫ t in (erU x c)..1, A n k (tail (erLaw x c) t) =
      ∫ t in (erU x c)..1, A n k ((1 - c) * x / (t - c)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hu]
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
    rw [tail_erLaw_high hx hx1 hc ht.1.le (lt_of_le_of_ne ht.2 ht1)]
  rw [e1, e2, integral_A_ratio (mul_pos (sub_pos.2 hc) hx) hcu hu, h2,
    div_self (mul_ne_zero h1c hx.ne'), mul_div_cancel_left₀ _ h1c, A_one hkn, I_one, W]
  linear_combination (k : ℝ) * h2

/-- The buyer-level identity (B-2), for one fixed vector of rival reports. -/
theorem identity_erLaw (ha : a ≤ erU x c) {ξ : ℝ → ℝ} (hm : Measurable ξ) {B : ℝ}
    (hB : ∀ z ∈ Set.Icc a 1, |ξ z| ≤ B) :
    ∫ t, (t * ξ t - ∫ z in a..t, ξ z) ∂(erLaw x c) =
      c * ∫ t, ξ t ∂(erLaw x c) + (1 - c) * x * ξ 1 - ∫ t in a..(erU x c), ξ t := by
  have hu := erU_le_one (c := c) hx1 hc
  have hcu := c_lt_erU hx hc
  have ha1 := ha.trans hu
  have hF := isLaw_erLaw hx hx1 hc ha
  haveI := hF.prob
  have hii : ∀ p ∈ Set.Icc a 1, ∀ q ∈ Set.Icc a 1, p ≤ q → IntervalIntegrable ξ volume p q := by
    intro p hp q hq hpq
    refine (intervalIntegrable_const (c := B)).mono_fun hm.aestronglyMeasurable ?_
    rw [uIoc_of_le hpq]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hB t ⟨hp.1.trans ht.1.le, ht.2.trans hq.2⟩).trans (le_abs_self B)
  have hi1 : Integrable (fun t => t * ξ t) (erLaw x c) := by
    refine Integrable.of_bound (C := max |a| |1| * B) (by fun_prop) ?_
    filter_upwards [hF.ae_mem] with t ht
    rw [norm_mul]
    exact mul_le_mul (abs_le_max_abs_abs ht.1 ht.2) (hB t ht) (norm_nonneg _) (by positivity)
  have hi0 : Integrable ξ (erLaw x c) := by
    refine Integrable.of_bound (C := B) (by fun_prop) ?_
    filter_upwards [hF.ae_mem] with t ht using hB t ht
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 ⟨ha1, le_rfl⟩)
  have hi2 : Integrable (fun t => ∫ z in a..t, ξ z) (erLaw x c) := by
    refine Integrable.of_bound (C := B * (1 - a)) ?_ ?_
    · have e : (fun t => ∫ z in a..t, ξ z) =ᵐ[erLaw x c]
          fun t => ∫ z in Set.Ioc a 1, (if z ≤ t then (1 : ℝ) else 0) * ξ z := by
        filter_upwards [hF.ae_mem] with t ht
        rw [intervalIntegral.integral_of_le ht.1, ← integral_indicator measurableSet_Ioc,
          ← integral_indicator measurableSet_Ioc]
        congr 1; ext z
        simp only [Set.indicator, Set.mem_Ioc]
        have := ht.2
        by_cases h1 : z ≤ t <;> by_cases h2 : a < z
        · simp [h1, h2, h1.trans this]
        · simp [h2]
        · simp [h1]
        · simp [h2]
      refine AEStronglyMeasurable.congr ?_ e.symm
      have hmm : Measurable fun p : ℝ × ℝ => (if p.2 ≤ p.1 then (1 : ℝ) else 0) * ξ p.2 :=
        (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
          measurable_const).mul (hm.comp measurable_snd)
      exact (hmm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · filter_upwards [hF.ae_mem] with t ht
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t) (f := ξ) (C := B)
        fun z hz => by
          rw [uIoc_of_le ht.1] at hz; exact hB z ⟨hz.1.le, hz.2.trans ht.2⟩
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hB0)
      rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  rw [integral_sub hi1 hi2, integral_primitive hF hm hB ha1]
  have e0 : ∫ t, t * ξ t ∂(erLaw x c) = c * ∫ t, ξ t ∂(erLaw x c) +
      ∫ t, (t - c) * ξ t ∂(erLaw x c) := by
    rw [← integral_const_mul, ← integral_add (hi0.const_mul c)]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
    · exact (hi1.sub (hi0.const_mul c)).congr (Filter.Eventually.of_forall fun t => by
        simp only [Pi.sub_apply]; ring)
  have e1 : ∫ t, (t - c) * ξ t ∂(erLaw x c) =
      x * ((1 - c) * ξ 1) + ∫ t in (erU x c)..1, (1 - c) * x / (t - c) * ξ t := by
    rw [integral_erLaw_of_bdd hx hc (φ := fun t => (t - c) * ξ t) (by fun_prop)
      (B := (1 - c) * B) (fun t ht => ?_) hu]
    · congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hu] at ht
      have : t - c ≠ 0 := (sub_pos.2 (hcu.trans_le ht.1)).ne'
      field_simp
    · rw [abs_mul, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - c)]
      exact mul_le_mul (by linarith [ht.2]) (hB t ⟨ha.trans ht.1, ht.2⟩) (abs_nonneg _)
        (by linarith)
  have hm' : ∀ p ∈ Set.Icc a 1, ∀ q ∈ Set.Icc a 1, p ≤ q →
      IntervalIntegrable (fun z => ξ z * tail (erLaw x c) z) volume p q := by
    intro p hp q hq hpq
    refine (hii p hp q hq hpq).mono_fun
      (hm.mul (measurable_tail _)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (tail_nonneg _ _)]; exact tail_le_one _ _
  have e2 : ∫ z in a..1, ξ z * tail (erLaw x c) z =
      (∫ z in a..(erU x c), ξ z) + ∫ z in (erU x c)..1, (1 - c) * x / (z - c) * ξ z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hm' a ⟨le_rfl, ha1⟩ _ ⟨ha, hu⟩ ha) (hm' _ ⟨ha, hu⟩ 1 ⟨ha1, le_rfl⟩ hu)]
    congr 1
    · refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ha]
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
      rw [tail_erLaw_low hx hx1 hc ht.2 (lt_of_le_of_ne (ht.2.trans hu) ht1), mul_one]
    · refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hu]
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
      rw [tail_erLaw_high hx hx1 hc ht.1.le (lt_of_le_of_ne ht.2 ht1), mul_comm]
  rw [e0, e1, e2]; ring

end erLaw

end RMUA
