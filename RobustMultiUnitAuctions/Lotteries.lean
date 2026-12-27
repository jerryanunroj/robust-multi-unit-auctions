import RobustMultiUnitAuctions.Theorem4

/-!
# Which threshold lotteries are optimal? (Appendix B.3, Proposition B-1)

`Control` is the control equation (B-9) together with absolute continuity and support. This file
proves (B-11) in integrated form, the two identities for `Θ(μ)` and `Δ(μ)` after it, and that the control equation is sufficient and
necessary for optimality among lotteries over the two formats.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a x c lam : ℝ}

/-- Product rule for a smooth function times a primitive of an integrable function. -/
theorem prod_primitive {φ φ' g K : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hφ : ∀ t ∈ Set.Icc u v, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (Set.Icc u v))
    (hg : IntervalIntegrable g volume u v) (hK : ∀ t ∈ Set.Icc u v, K t = K u + ∫ z in u..t, g z) :
    IntervalIntegrable (fun t => φ' t * K t + φ t * g t) volume u v ∧
    ∫ t in u..v, (φ' t * K t + φ t * g t) = φ v * K v - φ u * K u := by
  have hu : u ∈ Set.uIcc u v := left_mem_uIcc
  have hI : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv
  have iφ : IntervalIntegrable φ' volume u v := ContinuousOn.intervalIntegrable (by rwa [hI])
  have hφc : ContinuousOn φ (Set.uIcc u v) := fun t ht => (hφ t (hI ▸ ht)).continuousAt.continuousWithinAt
  set F := fun t => ∫ z in u..t, φ' z
  set G := fun t => ∫ z in u..t, g z
  have aF : AbsolutelyContinuousOnInterval F u v := iφ.absolutelyContinuousOnInterval_intervalIntegral hu
  have aG : AbsolutelyContinuousOnInterval G u v := hg.absolutelyContinuousOnInterval_intervalIntegral hu
  have hFe : ∀ t ∈ Set.Icc u v, F t = φ t - φ u := fun t ht =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hφ s (by
      rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
      (iφ.mono_set (by rw [hI, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2))
  have h1 := aF.integral_deriv_mul_eq_sub aG
  have hF0 : F u = 0 := intervalIntegral.integral_same
  have h2 : ∫ t in u..v, (φ' t * G t + F t * g t) = F v * G v := by
    rw [hF0, zero_mul, sub_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [iφ.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral] with t t1 t2 ht
    have ht' : t ∈ Set.uIcc u v := Set.uIoc_subset_uIcc ht
    rw [(t1 ht' u hu).deriv, (t2 ht' u hu).deriv]
  have iG : IntervalIntegrable (fun t => φ' t * G t) volume u v := iφ.mul_continuousOn aG.continuousOn
  have iF : IntervalIntegrable (fun t => F t * g t) volume u v := hg.continuousOn_mul aF.continuousOn
  have e : Set.EqOn (fun t => (φ' t * G t + F t * g t) + (K u * φ' t + φ u * g t))
      (fun t => φ' t * K t + φ t * g t) (Set.uIcc u v) := fun t ht => by
    rw [hI] at ht
    beta_reduce
    rw [hK t ht, hFe t ht]; simp only [G]; ring
  have iS := (iG.add iF).add ((iφ.const_mul (K u)).add (hg.const_mul (φ u)))
  refine ⟨iS.congr (fun t ht => e (Set.uIoc_subset_uIcc ht)), ?_⟩
  rw [← intervalIntegral.integral_congr e, intervalIntegral.integral_add (iG.add iF)
    ((iφ.const_mul (K u)).add (hg.const_mul (φ u))), h2,
    intervalIntegral.integral_add (iφ.const_mul (K u)) (hg.const_mul (φ u)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change F v * G v + (K u * F v + φ u * G v) = _
  rw [hFe v ⟨huv, le_rfl⟩, hK v ⟨huv, le_rfl⟩]; simp only [G]; ring

/-- The control equation (B-9) for a lottery with densities supported on `[u,1]`. -/
structure Control (n k : ℕ) (lam x c : ℝ) (ℓ : Lottery a 1) (gV gP : ℝ → ℝ) : Prop where
  has : ℓ.HasDensities 0 gV gP
  low : ∀ t ∉ Set.Ioo (erU x c) 1, gV t = 0 ∧ gP t = 0
  ctl : ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)),
    (t - c) * (gV t + gam n k (qs x c t) * gP t) + h n k (qs x c t) * ℓ.cdf t = lam

theorem Lottery.cdf_one (ℓ : Lottery a 1) : ℓ.cdf 1 = 1 := by
  unfold Lottery.cdf
  have : (ℓ.KV + ℓ.KP) (Set.Iic 1) = 1 := by
    rw [prob_compl_eq_zero_iff measurableSet_Iic |>.symm]
    refine measure_mono_null (fun z hz => ?_) ℓ.supp
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_Icc, not_and] at hz ⊢
    exact fun _ => hz
  simp [measureReal_def, this]

namespace ThrHyp
variable (H : ThrHyp n k lam a x c)
include H

theorem qmem' {t : ℝ} (ht : t ∈ Set.Icc (erU x c) 1) : qs x c t ∈ Set.Icc x 1 := by
  constructor
  · rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1, qs_one H.hc]
    · have := (qs_strictAntiOn H.hx H.hc).antitoneOn ht.1 H.u_lt_one.le ht.2
      rwa [qs_one H.hc] at this
  · rw [← qs_u H.hx H.hc]
    exact (qs_strictAntiOn H.hx H.hc).antitoneOn (Set.mem_Ici.2 le_rfl) ht.1 ht.1

theorem hasDerivAt_Dq {t : ℝ} (ht : t ∈ Set.Icc (erU x c) 1) :
    HasDerivAt (fun t => D n k (qs x c t)) (qs x c t * dD n k (qs x c t) / (t - c)) t := by
  refine ((hasDerivAt_D H.hk _).comp t (hasDerivAt_qs H.hx H.hc ht.1)).congr_deriv ?_
  ring

theorem hasDerivAt_Jq {t : ℝ} (ht : t ∈ Set.Icc (erU x c) 1) :
    HasDerivAt (fun t => J n k (qs x c t))
      ((1 - qs x c t) * (qs x c t * dD n k (qs x c t)) / (t - c)) t := by
  refine ((hasDerivAt_J H.hk _).comp t (hasDerivAt_qs H.hx H.hc ht.1)).congr_deriv ?_
  ring

theorem hasDerivAt_Iq {t : ℝ} (ht : t ∈ Set.Icc (erU x c) 1) :
    HasDerivAt (fun t => I n k (qs x c t)) (D n k (qs x c t) / (t - c)) t := by
  have hq := qs_pos H.hx H.hc ht.1
  refine ((hasDerivAt_I hq).comp t (hasDerivAt_qs H.hx H.hc ht.1)).congr_deriv ?_
  field_simp

theorem hasDerivAt_ILq {t : ℝ} (ht : t ∈ Set.Icc (erU x c) 1) :
    HasDerivAt (fun t => I n k (qs x c t) - L n k (qs x c t))
      ((1 - qs x c t) * D n k (qs x c t) / (t - c)) t := by
  refine ((H.hasDerivAt_Iq ht).sub ((hasDerivAt_L _).comp t (hasDerivAt_qs H.hx H.hc ht.1))).congr_deriv ?_
  ring

theorem contOn_div {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun t => f (qs x c t) / (t - c)) (Set.Icc (erU x c) 1) :=
  (hf.comp_continuousOn ((continuousOn_qs H.hx H.hc).mono fun _ ht => ht.1)).div (by fun_prop)
    fun t ht => (H.tc_pos ht.1).ne'

variable {ℓ : Lottery a 1} {gV gP : ℝ → ℝ} (Co : Control n k lam x c ℓ gV gP)
include Co

theorem ctl_ii {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    IntervalIntegrable gV volume s t ∧ IntervalIntegrable gP volume s t := by
  constructor <;> rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst]
  · exact Co.has.iV.mono_set (Set.Ioo_subset_Ioo has ht)
  · exact Co.has.iP.mono_set (Set.Ioo_subset_Ioo has ht)

theorem ctl_low : ∫ s in a..(erU x c), (gV s + gP s) = 0 := by
  rw [intervalIntegral.integral_of_le H.ha]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have := Co.low t fun h => not_lt.2 ht.2 h.1
  rw [this.1, this.2, add_zero]

theorem ctl_cdf {t : ℝ} (ht : t ∈ Set.Icc (erU x c) 1) : ℓ.cdf t = ∫ s in (erU x c)..t, (gV s + gP s) := by
  have i1 := H.ctl_ii Co le_rfl H.ha H.u_lt_one.le
  have i2 := H.ctl_ii Co H.ha ht.1 ht.2
  have key : ∫ s in a..t, (gV s + gP s) = ∫ s in (erU x c)..t, (gV s + gP s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1.1.add i1.2) (i2.1.add i2.2),
      H.ctl_low Co, zero_add]
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [← key, h1, ℓ.cdf_one]
    have h2 : (ℓ.KV + ℓ.KP).real Set.univ = 1 := probReal_univ
    haveI := isFinite_dens_part Co.has.iV
    haveI := isFinite_dens_part Co.has.iP
    have e : ℓ.KV = (volume.restrict (Set.Ioo a 1)).withDensity fun t => ENNReal.ofReal (gV t) := by
      rw [Co.has.eqV]; simp
    rw [measureReal_add_apply, e, Co.has.eqP, real_dens_part Co.has.mV Co.has.nnV Co.has.iV MeasurableSet.univ,
      real_dens_part Co.has.mP Co.has.nnP Co.has.iP MeasurableSet.univ, Set.inter_univ] at h2
    rw [intervalIntegral.integral_of_le (H.ha.trans H.u_lt_one.le), integral_Ioc_eq_integral_Ioo,
      integral_add Co.has.iV Co.has.iP, h2]
  · rw [Co.has.cdf_eq ⟨H.ha.trans ht.1, h1⟩, zero_add, key]

theorem ctl_cdf_u : ℓ.cdf (erU x c) = 0 := by
  rw [H.ctl_cdf Co ⟨le_rfl, H.u_lt_one.le⟩, intervalIntegral.integral_same]

theorem ctl_cdf' {s t : ℝ} (hs : erU x c ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ℓ.cdf t = ℓ.cdf s + ∫ z in s..t, (gV z + gP z) := by
  have i1 := H.ctl_ii Co H.ha hs (hst.trans ht)
  have i2 := H.ctl_ii Co (H.ha.trans hs) hst ht
  rw [H.ctl_cdf Co ⟨hs, hst.trans ht⟩, H.ctl_cdf Co ⟨hs.trans hst, ht⟩,
    intervalIntegral.integral_add_adjacent_intervals (i1.1.add i1.2) (i2.1.add i2.2)]

theorem ctl_ae {s t : ℝ} (hs : erU x c ≤ s) (hst : s ≤ t) (ht : t ≤ 1) {p : ℝ → Prop}
    (h : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)), p z) : ∀ᵐ z, z ∈ Set.uIoc s t → p z := by
  rw [ae_restrict_iff' measurableSet_Ioo] at h
  filter_upwards [h, Measure.ae_ne volume (1 : ℝ)] with z h1 h2 h3
  rw [Set.uIoc_of_le hst] at h3
  exact h1 ⟨hs.trans_lt h3.1, lt_of_le_of_ne (h3.2.trans ht) h2⟩

/-- First line of (B-11), integrated. -/
theorem prod_D {s t : ℝ} (hs : erU x c ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    IntervalIntegrable (fun z => D n k (qs x c z) * (1 - gam n k (qs x c z)) * gP z) volume s t ∧
    D n k (qs x c t) * ℓ.cdf t - D n k (qs x c s) * ℓ.cdf s =
      lam * (I n k (qs x c t) - I n k (qs x c s)) +
        ∫ z in s..t, D n k (qs x c z) * (1 - gam n k (qs x c z)) * gP z := by
  have hsub : Set.Icc s t ⊆ Set.Icc (erU x c) 1 := Set.Icc_subset_Icc hs ht
  have i2 := H.ctl_ii Co (H.ha.trans hs) hst ht
  obtain ⟨j1, j2⟩ := prod_primitive hst (fun z hz => H.hasDerivAt_Dq (hsub hz))
    ((H.contOn_div (f := fun q => q * dD n k q) (continuous_id.mul continuous_dD)).mono hsub)
    (i2.1.add i2.2) (fun z hz => H.ctl_cdf' Co hs hz.1 (hz.2.trans ht))
  have jI : IntervalIntegrable (fun z => lam * (D n k (qs x c z) / (z - c))) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hst]
    exact continuousOn_const.mul ((H.contOn_div continuous_D).mono hsub)
  have eI : ∫ z in s..t, lam * (D n k (qs x c z) / (z - c)) = lam * (I n k (qs x c t) - I n k (qs x c s)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => H.hasDerivAt_Iq (hsub (by rwa [Set.uIcc_of_le hst] at hz)))]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hst]; exact (H.contOn_div continuous_D).mono hsub
  have hae : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)),
      qs x c z * dD n k (qs x c z) / (z - c) * ℓ.cdf z + D n k (qs x c z) * (gV z + gP z) -
        lam * (D n k (qs x c z) / (z - c)) = D n k (qs x c z) * (1 - gam n k (qs x c z)) * gP z := by
    filter_upwards [Co.ctl, ae_restrict_mem measurableSet_Ioo] with z h1 hz
    have hq := H.qmem hz
    have h0 := (H.tc_pos hz.1.le).ne'
    rw [q_mul_dD H.hk H.hkn, ← h_mul_D H.hk hq.1.le hq.2, ← h1]
    field_simp; ring
  have hae' := H.ctl_ae Co hs hst ht hae
  constructor
  · refine (j1.sub jI).congr_ae ?_
    rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  · rw [← intervalIntegral.integral_congr_ae hae', intervalIntegral.integral_sub j1 jI, j2, eI]; ring

/-- Second line of (B-11), integrated. -/
theorem prod_J {s t : ℝ} (hs : erU x c ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    IntervalIntegrable (fun z => (1 - qs x c z) * D n k (qs x c z) * (1 - gam n k (qs x c z)) * gV z) volume s t ∧
    J n k (qs x c t) * ℓ.cdf t - J n k (qs x c s) * ℓ.cdf s =
      lam * ((I n k (qs x c t) - L n k (qs x c t)) - (I n k (qs x c s) - L n k (qs x c s))) -
        ∫ z in s..t, (1 - qs x c z) * D n k (qs x c z) * (1 - gam n k (qs x c z)) * gV z := by
  have hsub : Set.Icc s t ⊆ Set.Icc (erU x c) 1 := Set.Icc_subset_Icc hs ht
  have i2 := H.ctl_ii Co (H.ha.trans hs) hst ht
  obtain ⟨j1, j2⟩ := prod_primitive hst (fun z hz => H.hasDerivAt_Jq (hsub hz))
    ((H.contOn_div (f := fun q => (1 - q) * (q * dD n k q))
      ((continuous_const.sub continuous_id).mul (continuous_id.mul continuous_dD))).mono hsub)
    (i2.1.add i2.2) (fun z hz => H.ctl_cdf' Co hs hz.1 (hz.2.trans ht))
  have hcf : Continuous fun q => (1 - q) * D n k q := (continuous_const.sub continuous_id).mul continuous_D
  have jI : IntervalIntegrable (fun z => lam * ((1 - qs x c z) * D n k (qs x c z) / (z - c))) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hst]
    exact continuousOn_const.mul ((H.contOn_div hcf).mono hsub)
  have eI : ∫ z in s..t, lam * ((1 - qs x c z) * D n k (qs x c z) / (z - c)) =
      lam * ((I n k (qs x c t) - L n k (qs x c t)) - (I n k (qs x c s) - L n k (qs x c s))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => H.hasDerivAt_ILq (hsub (by rwa [Set.uIcc_of_le hst] at hz)))]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hst]; exact (H.contOn_div hcf).mono hsub
  have hae : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)),
      lam * ((1 - qs x c z) * D n k (qs x c z) / (z - c)) -
        ((1 - qs x c z) * (qs x c z * dD n k (qs x c z)) / (z - c) * ℓ.cdf z +
          J n k (qs x c z) * (gV z + gP z)) =
        (1 - qs x c z) * D n k (qs x c z) * (1 - gam n k (qs x c z)) * gV z := by
    filter_upwards [Co.ctl, ae_restrict_mem measurableSet_Ioo] with z h1 hz
    have hq := H.qmem hz
    have h0 := (H.tc_pos hz.1.le).ne'
    have hD := (D_pos (n := n) H.hk hq.1.le hq.2).ne'
    have h1q := (sub_pos.2 hq.2).ne'
    have eg : J n k (qs x c z) = gam n k (qs x c z) * ((1 - qs x c z) * D n k (qs x c z)) := by
      unfold gam; field_simp
    rw [q_mul_dD H.hk H.hkn, ← h_mul_D H.hk hq.1.le hq.2, eg, ← h1]
    field_simp; ring
  have hae' := H.ctl_ae Co hs hst ht hae
  constructor
  · refine (jI.sub j1).congr_ae ?_
    rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  · rw [← intervalIntegral.integral_congr_ae hae', intervalIntegral.integral_sub jI j1, j2, eI]; ring

/-- The formula for `Θ(μ)` after (B-11). -/
theorem weight_P : ∫ z in (erU x c)..1, D n k (qs x c z) * (1 - gam n k (qs x c z)) * gP z = Theta n k lam x := by
  have := (H.prod_D Co le_rfl H.u_lt_one.le le_rfl).2
  rw [H.ctl_cdf_u Co, ℓ.cdf_one, qs_one H.hc, qs_u H.hx H.hc, I_one] at this
  unfold Theta; linarith

/-- The formula for `Δ(μ)` after (B-11). -/
theorem weight_V : ∫ z in (erU x c)..1, (1 - qs x c z) * D n k (qs x c z) * (1 - gam n k (qs x c z)) * gV z =
    Delta n k lam x := by
  have := (H.prod_J Co le_rfl H.u_lt_one.le le_rfl).2
  rw [H.ctl_cdf_u Co, ℓ.cdf_one, qs_one H.hc, qs_u H.hx H.hc, I_one, L_one] at this
  unfold Delta; linarith

theorem fP_nonneg (z : ℝ) (hz : z ∈ Set.Icc (erU x c) 1) :
    0 ≤ D n k (qs x c z) * (1 - gam n k (qs x c z)) * gP z := by
  have hq := H.qmem' hz
  rcases hq.2.eq_or_lt with h1 | h1
  · rw [h1, D_one H.hkn]; simp
  · exact mul_nonneg (mul_nonneg (D_nonneg (H.hx.le.trans hq.1) hq.2)
      (sub_pos.2 (gam_lt_one H.hk (H.hx.le.trans hq.1) h1)).le) (Co.has.nnP z)

theorem fV_nonneg (z : ℝ) (hz : z ∈ Set.Icc (erU x c) 1) :
    0 ≤ (1 - qs x c z) * D n k (qs x c z) * (1 - gam n k (qs x c z)) * gV z := by
  have hq := H.qmem' hz
  rcases hq.2.eq_or_lt with h1 | h1
  · rw [h1, D_one H.hkn]; simp
  · exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hq.2) (D_nonneg (H.hx.le.trans hq.1) hq.2))
      (sub_pos.2 (gam_lt_one H.hk (H.hx.le.trans hq.1) h1)).le) (Co.has.nnV z)

/-- If `Θ(x)=0` the lottery uses only reserves. -/
theorem gP_zero (hT : Theta n k lam x = 0) : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)), gP z = 0 := by
  have h1 := H.weight_P Co
  have hi := (H.prod_D Co le_rfl H.u_lt_one.le le_rfl).1
  rw [hT, intervalIntegral.integral_eq_zero_iff_of_nonneg_ae] at h1
  · have h2 := ae_restrict_of_ae_restrict_of_subset (s := Set.Ioo (erU x c) 1) (fun z hz => Or.inl ⟨hz.1, hz.2.le⟩) h1
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with z hz1 hz
    have hq := H.qmem hz
    simp only [Pi.zero_apply] at hz1
    exact (mul_eq_zero.1 hz1).resolve_left (mul_pos (D_pos H.hk hq.1.le hq.2)
      (sub_pos.2 (gam_lt_one H.hk hq.1.le hq.2))).ne'
  · rw [Set.Ioc_eq_empty (not_lt.2 H.u_lt_one.le), Set.union_empty]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz using H.fP_nonneg Co z ⟨hz.1.le, hz.2⟩
  · exact hi

/-- If `Δ(x)=0` the lottery uses only pooling. -/
theorem gV_zero (hD : Delta n k lam x = 0) : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)), gV z = 0 := by
  have h1 := H.weight_V Co
  have hi := (H.prod_J Co le_rfl H.u_lt_one.le le_rfl).1
  rw [hD, intervalIntegral.integral_eq_zero_iff_of_nonneg_ae] at h1
  · have h2 := ae_restrict_of_ae_restrict_of_subset (s := Set.Ioo (erU x c) 1) (fun z hz => Or.inl ⟨hz.1, hz.2.le⟩) h1
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with z hz1 hz
    have hq := H.qmem hz
    simp only [Pi.zero_apply] at hz1
    exact (mul_eq_zero.1 hz1).resolve_left (mul_pos (mul_pos (sub_pos.2 hq.2) (D_pos H.hk hq.1.le hq.2))
      (sub_pos.2 (gam_lt_one H.hk hq.1.le hq.2))).ne'
  · rw [Set.Ioc_eq_empty (not_lt.2 H.u_lt_one.le), Set.union_empty]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz using H.fV_nonneg Co z ⟨hz.1.le, hz.2⟩
  · exact hi

theorem cz (hc : c ≠ 0) : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)), gV z = 0 := H.gV_zero Co (H.cD hc)
theorem uz (hu : a ≠ erU x c) : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)), gP z = 0 := H.gP_zero Co (H.uT hu)

/-- The CDF bounds behind (B-10). -/
theorem cdf_bounds {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    GV n k lam x c t ≤ ℓ.cdf t ∧ GP n k lam x c t ≤ ℓ.cdf t ∧ ℓ.cdf t ≤ lam * HP n k (qs x c t) ∧
    ℓ.cdf t ≤ lam * HV n k (qs x c t) + Theta n k lam x / D n k (qs x c t) := by
  have hq := H.qmem ht
  have hD := D_pos (n := n) H.hk hq.1.le hq.2
  have hJ := J_pos H.hk H.hkn hq.1.le hq.2
  have pos1 : ∀ {f : ℝ → ℝ} {s v}, erU x c ≤ s → s ≤ v → v ≤ 1 → (∀ z ∈ Set.Icc (erU x c) 1, 0 ≤ f z) →
      0 ≤ ∫ z in s..v, f z := fun h1 h2 h3 hf =>
    intervalIntegral.integral_nonneg h2 fun z hz => hf z ⟨h1.trans hz.1, hz.2.trans h3⟩
  have a1 := (H.prod_D Co le_rfl ht.1.le ht.2.le).2
  have a2 := (H.prod_D Co ht.1.le ht.2.le le_rfl).2
  have b1 := (H.prod_J Co le_rfl ht.1.le ht.2.le).2
  have b2 := (H.prod_J Co ht.1.le ht.2.le le_rfl).2
  have p1 := pos1 le_rfl ht.1.le ht.2.le (H.fP_nonneg Co)
  have p2 := pos1 ht.1.le ht.2.le le_rfl (H.fP_nonneg Co)
  have p3 := pos1 le_rfl ht.1.le ht.2.le (H.fV_nonneg Co)
  have p4 := pos1 ht.1.le ht.2.le le_rfl (H.fV_nonneg Co)
  rw [H.ctl_cdf_u Co, qs_u H.hx H.hc, I_one] at a1 b1
  rw [ℓ.cdf_one, qs_one H.hc] at a2 b2
  rw [L_one] at b1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold GV HV; rw [← mul_div_assoc, div_le_iff₀ hD]; linarith
  · unfold GP HP Delta; rw [← mul_div_assoc, ← sub_div, div_le_iff₀ hJ]; linarith
  · unfold HP; rw [← mul_div_assoc, le_div_iff₀ hJ]; linarith
  · unfold HV Theta; rw [← mul_div_assoc, ← add_div, le_div_iff₀ hD]; linarith

theorem cdf_pos' {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : 0 < ℓ.cdf t :=
  (H.GV_pos ht).trans_le (H.cdf_bounds Co ht).1

/-- **Sufficiency**: a lottery solving the control equation has worst loss `Ψ`, attained only at `F⋆`. -/
theorem control_worst {F : Measure ℝ} (hF : IsLaw a 1 F) :
    lotLoss n k a 1 lam ℓ F ≤ psi n k lam x c ∧
      (lotLoss n k a 1 lam ℓ F = psi n k lam x c → F = erLaw x c) := by
  have hiff : ∀ {p : ℝ → Prop} {g : ℝ → ℝ}, Measurable g → (∀ t ∉ Set.Ioo (erU x c) 1, g t = 0) →
      (∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)), g z ≠ 0 → p z) →
      ∀ᵐ s ∂((volume.restrict (Set.Ioo a 1)).withDensity fun t => ENNReal.ofReal (g t)),
        s ∈ Set.Icc (erU x c) 1 ∧ p s := by
    intro p g hg h0 hp
    rw [ae_withDensity_iff (by fun_prop)]
    rw [ae_restrict_iff' measurableSet_Ioo] at hp
    filter_upwards [ae_restrict_of_ae hp] with z h1 h2
    have hg0 : g z ≠ 0 := fun h => h2 (by rw [h]; simp)
    have hz : z ∈ Set.Ioo (erU x c) 1 := by by_contra hz; exact hg0 (h0 z hz)
    exact ⟨⟨hz.1.le, hz.2.le⟩, h1 hz hg0⟩
  have hstar : lotLoss n k a 1 lam ℓ (erLaw x c) = psi n k lam x c := by
    refine lotLoss_erLaw H.hx H.hx1.le H.hc H.hkn.le H.ha ℓ ?_ ?_
    · have e : ℓ.KV = (volume.restrict (Set.Ioo a 1)).withDensity fun t => ENNReal.ofReal (gV t) := by
        rw [Co.has.eqV]; simp
      rw [e]
      refine (hiff (p := fun _ => c = 0) Co.has.mV (fun t ht => (Co.low t ht).1) ?_).mono fun s hs =>
        ⟨hs.1, by rw [hs.2]; ring⟩
      by_cases hc : c = 0
      · exact Eventually.of_forall fun _ _ => hc
      · filter_upwards [H.cz Co hc] with z hz h using absurd hz h
    · rw [Co.has.eqP]
      refine hiff (p := fun _ => a = erU x c) Co.has.mP (fun t ht => (Co.low t ht).2) ?_
      by_cases hc : a = erU x c
      · exact Eventually.of_forall fun _ _ => hc
      · filter_upwards [H.uz Co hc] with z hz h using absurd hz h
  rw [← hstar]
  refine Co.has.worst_of_control H.hk H.hkn H.hlam H.hx H.hx1.le H.hc H.ha (fun t ht => ?_) ?_ hF
  · have h1 := Co.low t fun h => not_lt.2 ht.2.le h.1
    refine ⟨h1.1, h1.2, le_antisymm ?_ measureReal_nonneg⟩
    rw [← H.ctl_cdf_u Co]; exact ℓ.cdf_mono ht.2.le
  · have hV : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)), z * gV z = (z - c) * gV z := by
      by_cases hc : c = 0
      · exact Eventually.of_forall fun z => by rw [hc, sub_zero]
      · filter_upwards [H.cz Co hc] with z hz; rw [hz]; ring
    have hP : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)),
        (z - a) * gP z = (z - c) * (1 - qs x c z) * gP z := by
      by_cases hc : a = erU x c
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        have h3 : z - a = (z - c) * (1 - qs x c z) := by
          have := (H.tc_pos hz.1.le).ne'
          rw [hc]; unfold erU qs; field_simp; ring
        rw [h3]
      · filter_upwards [H.uz Co hc] with z hz; rw [hz]; ring
    filter_upwards [hV, hP, Co.ctl, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 ht
    refine ⟨H.cdf_pos' Co ht, ?_⟩
    have h1q := (sub_pos.2 (H.qmem ht).2).ne'
    unfold slope
    rw [h1, h2, ← h3]; field_simp; ring

end ThrHyp

end RMUA
