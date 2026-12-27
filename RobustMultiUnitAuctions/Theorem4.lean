import RobustMultiUnitAuctions.Necessary

/-!
# Theorem 4: the optimal common random reserve
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam p s : ℝ}

/-- The reserve CDF `K` of Proposition C-2. -/
noncomputable def Kcdf (n k : ℕ) (lam p s t : ℝ) : ℝ :=
  if t < s then lam / h n k p else lam * Hcap n k (p * s / t) p

/-- What the three rows of the table have in common. -/
structure ResHyp (n k : ℕ) (lam a p s : ℝ) : Prop where
  hk : 1 ≤ k
  hkn : k < n
  hlam : 0 < lam
  ha0 : 0 ≤ a
  ha1 : a < 1
  hp0 : 0 < p
  hp1 : p ≤ 1
  has : a ≤ s
  hs0 : 0 < s
  hs1 : s ≤ 1
  /-- `λH(y;p)=1`, i.e. `K(1)=1` -/
  root : lam * Hcap n k (p * s) p = 1
  /-- the floor earns at least as much as the other reserves -/
  floor : 0 ≤ n * D n k p * (a * gg n k p - p * s)
  /-- in the gap case the floor ties the high reserves, or there are no high reserves -/
  gap : p < 1 → a < s ∧ (p * s = a * gg n k p ∨ s = 1)
  y1 : p * s < 1

namespace ResHyp
variable (H : ResHyp n k lam a p s)
include H

theorem isLaw : IsLaw a 1 (gapLaw a p s) := isLaw_gap H.has H.hs0 H.hs1 H.hp0 H.hp1
theorem y0 : 0 < p * s := mul_pos H.hp0 H.hs0

/-- `H(p;p)=1/h(p)`, so the two branches of the reserve CDF in Proposition C-2 agree at `s`. -/
theorem K_at_s : Kcdf n k lam p s s = lam / h n k p := by
  unfold Kcdf
  rw [if_neg (lt_irrefl _), mul_div_assoc, div_self H.hs0.ne', mul_one, Hcap_of_ge le_rfl]; ring

theorem K_at_one : Kcdf n k lam p s 1 = 1 := by
  unfold Kcdf; rw [if_neg (not_lt.2 H.hs1), div_one]; exact H.root

/-- For `s=1` the seller uses no reserve and `p=π₀`. -/
theorem beta_one (h1 : s = 1) : lam / h n k p = 1 := by rw [← H.K_at_s, h1]; exact h1 ▸ H.K_at_one

theorem q_mem {t : ℝ} (ht : t ∈ Set.Ioc s 1) : p * s / t ∈ Set.Ico (p * s) p := by
  have ht0 := H.hs0.trans ht.1
  constructor
  · rw [le_div_iff₀ ht0]; exact mul_le_of_le_one_right H.y0.le ht.2
  · rw [div_lt_iff₀ ht0]; exact mul_lt_mul_of_pos_left ht.1 H.hp0

/-- The reserve equation `tK'+h(y/t)K=λ`. -/
theorem hasDerivAt_K {t : ℝ} (ht : t ∈ Set.Ioo s 1) :
    HasDerivAt (Kcdf n k lam p s) ((lam - h n k (p * s / t) * Kcdf n k lam p s t) / t) t := by
  have hq := H.q_mem ⟨ht.1, ht.2.le⟩
  have hq0 := H.y0.trans_le hq.1
  have hq1 := hq.2.trans_le H.hp1
  have ht0 := H.hs0.trans ht.1
  have hD := (D_pos (n := n) H.hk hq0.le hq1).ne'
  have e : Kcdf n k lam p s =ᶠ[𝓝 t] fun t => lam * (Ncap n k (p * s / t) p / D n k (p * s / t)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    unfold Kcdf
    rw [if_neg (not_lt.2 hz.1.le), Hcap_of_lt (H.q_mem ⟨hz.1, hz.2.le⟩).2]
  have hr : HasDerivAt (fun t => p * s / t) (-(p * s / t) / t) t := by
    have := hasDerivAt_ratio (κ := p * s) (c := 0) ht0
    simpa using this
  have hN : HasDerivAt (fun q => Ncap n k q p) (-(D n k (p * s / t) / (p * s / t))) (p * s / t) :=
    ((hasDerivAt_I hq0).sub_const _).add_const _
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  refine (((hN.comp t hr).div ((hasDerivAt_D H.hk _).comp t hr) hD).const_mul lam).congr_deriv ?_
  rw [e.eq_of_nhds, dD_eq H.hk H.hkn hq0 hq1]
  simp only [Function.comp]
  have hy := H.hp0.ne'
  have hs := H.hs0.ne'
  field_simp

theorem K_mem {t : ℝ} (ht : t ∈ Set.Ioc s 1) :
    0 < Kcdf n k lam p s t ∧ h n k (p * s / t) * Kcdf n k lam p s t < lam := by
  have hq := H.q_mem ht
  have hq0 := H.y0.trans_le hq.1
  unfold Kcdf
  rw [if_neg (not_lt.2 ht.1.le)]
  have h1 := h_mul_Hcap_lt H.hk H.hkn hq0 hq.2 H.hp1
  exact ⟨mul_pos H.hlam (Hcap_pos H.hk H.hkn hq0 hq.2 H.hp1), by nlinarith [H.hlam]⟩

theorem K_continuousOn : ContinuousOn (Kcdf n k lam p s) (Set.Icc s 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hst | hst
  swap
  · -- away from `s`
    have hq := H.q_mem ⟨hst, ht.2⟩
    have hq0 := H.y0.trans_le hq.1
    have ht0 := H.hs0.trans hst
    have e : Set.EqOn (Kcdf n k lam p s) (fun t => lam * (Ncap n k (p * s / t) p / D n k (p * s / t)))
        (Set.Ioc s 1) := fun z hz => by
      unfold Kcdf; rw [if_neg (not_lt.2 hz.1.le), Hcap_of_lt (H.q_mem hz).2]
    have hr : ContinuousAt (fun t => p * s / t) t := continuousAt_const.div continuousAt_id ht0.ne'
    have hc : ContinuousAt (fun t => lam * (Ncap n k (p * s / t) p / D n k (p * s / t))) t := by
      refine (ContinuousAt.div ?_ (continuous_D.continuousAt.comp hr)
        (D_pos H.hk hq0.le (hq.2.trans_le H.hp1)).ne').const_mul lam
      exact ((ContinuousAt.comp (f := fun t => p * s / t) (g := I n k)
        (hasDerivAt_I hq0).continuousAt hr).sub continuousAt_const).add continuousAt_const
    refine ((hc.continuousWithinAt (s := Set.Ioc s 1)).congr e (e ⟨hst, ht.2⟩)).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Set.Ioi s, isOpen_Ioi, hst, fun z hz => ⟨hz.1, hz.2.2⟩⟩
  · subst hst
    have hr : ContinuousAt (fun t => p * s / t) s := continuousAt_const.div continuousAt_id H.hs0.ne'
    have hrs : p * s / s = p := by rw [mul_div_assoc, div_self H.hs0.ne', mul_one]
    rcases eq_or_lt_of_le H.hp1 with h1 | h1
    · -- `p=1`: the average tends to zero
      have hKs : Kcdf n k lam p s s = 0 := by
        rw [H.K_at_s, h1]; unfold h; rw [D_one H.hkn]; simp
      have hcI : ContinuousWithinAt (Kcdf n k lam p s) (Set.Ioc s 1) s := by
        unfold ContinuousWithinAt
        rw [hKs]
        have h2 : Tendsto (fun t => p * s / t) (𝓝[Set.Ioc s 1] s) (𝓝[<] 1) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have := hr.tendsto; rw [hrs, h1] at this
            rw [h1]; exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht using (H.q_mem ht).2.trans_le H.hp1
        have h3 := ((tendsto_HV_one H.hk H.hkn).comp h2).const_mul lam
        rw [mul_zero] at h3
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        unfold Kcdf
        rw [if_neg (not_lt.2 ht.1.le), h1, Hcap_one H.hkn]
        · simp
        · have := (H.q_mem ht).2; rwa [h1] at this
      have : Set.Icc s 1 = insert s (Set.Ioc s 1) := (Set.Ioc_insert_left H.hs1).symm
      rw [this]; exact continuousWithinAt_insert_self.2 hcI
    · -- `p<1`: one smooth formula on `[s,1]`
      have e : Set.EqOn (Kcdf n k lam p s) (fun t => lam * (Ncap n k (p * s / t) p / D n k (p * s / t)))
          (Set.Icc s 1) := fun z hz => by
        rcases eq_or_lt_of_le hz.1 with h2 | h2
        · subst h2
          beta_reduce
          rw [H.K_at_s, hrs, Ncap, sub_self, zero_add]
          have := (D_pos (n := n) H.hk H.hp0.le h1).ne'
          field_simp
        · unfold Kcdf; rw [if_neg (not_lt.2 hz.1), Hcap_of_lt (H.q_mem ⟨h2, hz.2⟩).2]
      have hq0 : 0 < p * s / s := by rw [hrs]; exact H.hp0
      have hc : ContinuousAt (fun t => lam * (Ncap n k (p * s / t) p / D n k (p * s / t))) s := by
        refine (ContinuousAt.div ?_ (continuous_D.continuousAt.comp hr)
          (D_pos H.hk hq0.le (by rw [hrs]; exact h1)).ne').const_mul lam
        exact ((ContinuousAt.comp (f := fun t => p * s / t) (g := I n k)
          (hasDerivAt_I hq0).continuousAt hr).sub continuousAt_const).add continuousAt_const
      exact (hc.continuousWithinAt (s := Set.Icc s 1)).congr e (e ⟨le_rfl, H.hs1⟩)

end ResHyp

/-- Density of the reserve above `s`. -/
noncomputable def resDens (n k : ℕ) (lam p s t : ℝ) : ℝ :=
  if t ∈ Set.Ioo s 1 then (lam - h n k (p * s / t) * Kcdf n k lam p s t) / t else 0

namespace ResHyp
variable (H : ResHyp n k lam a p s)
include H

theorem dens_nonneg (t : ℝ) : 0 ≤ resDens n k lam p s t := by
  unfold resDens; split_ifs with ht
  · exact div_nonneg (sub_nonneg.2 (H.K_mem ⟨ht.1, ht.2.le⟩).2.le) (H.hs0.trans ht.1).le
  · exact le_rfl

theorem dens_le (t : ℝ) : resDens n k lam p s t ≤ lam / s := by
  unfold resDens; split_ifs with ht
  · have hq := H.q_mem ⟨ht.1, ht.2.le⟩
    have h1 : 0 ≤ h n k (p * s / t) * Kcdf n k lam p s t :=
      mul_nonneg (h_nonneg (H.y0.trans_le hq.1).le (hq.2.trans_le H.hp1).le) (H.K_mem ⟨ht.1, ht.2.le⟩).1.le
    exact div_le_div₀ H.hlam.le (by linarith) H.hs0 ht.1.le
  · exact (div_pos H.hlam H.hs0).le

theorem continuousOn_h_ratio : ContinuousOn (fun t => h n k (p * s / t)) (Set.Ioo s 1) :=
  (continuousOn_h H.hk).comp (continuousOn_const.div continuousOn_id fun t ht => (H.hs0.trans ht.1).ne')
    fun t ht => ⟨(H.y0.trans_le (H.q_mem ⟨ht.1, ht.2.le⟩).1).le, (H.q_mem ⟨ht.1, ht.2.le⟩).2.trans_le H.hp1⟩

theorem dens_measurable : Measurable (resDens n k lam p s) := by
  classical
  refine ThrHyp.measurable_piece measurableSet_Ioo ?_
  exact (continuousOn_const.sub (H.continuousOn_h_ratio.mul
    (H.K_continuousOn.mono Ioo_subset_Icc_self))).div continuousOn_id fun t ht => (H.hs0.trans ht.1).ne'

theorem dens_integrableOn (S : Set ℝ) [IsFiniteMeasure (volume.restrict S)] :
    IntegrableOn (resDens n k lam p s) S :=
  Integrable.of_bound (C := lam / s) H.dens_measurable.aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (H.dens_nonneg t)]; exact H.dens_le t)

theorem dens_ii (x y : ℝ) : IntervalIntegrable (resDens n k lam p s) volume x y :=
  (intervalIntegrable_const (c := lam / s)).mono_fun H.dens_measurable.aestronglyMeasurable
    (Eventually.of_forall fun t => by
      beta_reduce
      rw [Real.norm_eq_abs, abs_of_nonneg (H.dens_nonneg t)]
      exact (H.dens_le t).trans (le_abs_self _))

theorem integral_dens_high {t : ℝ} (ht : t ∈ Set.Icc s 1) :
    ∫ z in s..t, resDens n k lam p s z = Kcdf n k lam p s t - lam / h n k p := by
  rw [← H.K_at_s]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (H.K_continuousOn.mono (Set.Icc_subset_Icc_right ht.2)) (fun z hz => ?_) (H.dens_ii _ _)
  have hz' : z ∈ Set.Ioo s 1 := ⟨hz.1, hz.2.trans_le ht.2⟩
  have := H.hasDerivAt_K hz'
  unfold resDens; rwa [if_pos hz']

theorem integral_dens_low {t : ℝ} (ht : t ∈ Set.Icc a s) :
    ∫ z in a..t, resDens n k lam p s z = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro z hz
    rw [uIcc_of_le ht.1] at hz
    unfold resDens; rw [if_neg (fun h1 => not_lt.2 (hz.2.trans ht.2) h1.1)]

theorem mass_one : lam / h n k p + ∫ t in a..1, (resDens n k lam p s t + 0) = 1 := by
  simp only [add_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (H.dens_ii a s) (H.dens_ii s 1),
    H.integral_dens_low ⟨H.has, le_rfl⟩, H.integral_dens_high ⟨H.hs1, le_rfl⟩, H.K_at_one]; ring

theorem beta_nonneg : 0 ≤ lam / h n k p := div_nonneg H.hlam.le (h_nonneg H.hp0.le H.hp1)

/-- The optimal reserve distribution. -/
noncomputable def lottery : Lottery a 1 :=
  Lottery.ofDensities H.ha1.le (lam / h n k p) (resDens n k lam p s) (fun _ => 0) H.beta_nonneg
    H.dens_measurable measurable_const H.dens_nonneg (fun _ => le_rfl) (H.dens_integrableOn _)
    (integrable_zero _ _ _) H.mass_one

theorem lottery_has : H.lottery.HasDensities (lam / h n k p) (resDens n k lam p s) (fun _ => 0) :=
  Lottery.ofDensities_has _ _ _ _ _ _ _ _ _ _ _ _

theorem lottery_KP : H.lottery.KP = 0 := by rw [H.lottery_has.eqP]; simp

theorem lottery_cdf {t : ℝ} (ht : t ∈ Set.Icc a 1) : H.lottery.cdf t = Kcdf n k lam p s t := by
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1, H.K_at_one]
    unfold Lottery.cdf
    have : (H.lottery.KV + H.lottery.KP) (Set.Iic 1) = 1 := by
      rw [prob_compl_eq_zero_iff measurableSet_Iic |>.symm]
      refine measure_mono_null (fun z hz => ?_) H.lottery.supp
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_Icc, not_and] at hz ⊢
      exact fun _ => hz
    simp [measureReal_def, this]
  · rw [H.lottery_has.cdf_eq ⟨ht.1, h1⟩]
    simp only [add_zero]
    rcases lt_or_ge t s with h2 | h2
    · rw [H.integral_dens_low ⟨ht.1, h2.le⟩]; unfold Kcdf; rw [if_pos h2]; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals (H.dens_ii a s) (H.dens_ii s t),
        H.integral_dens_low ⟨H.has, le_rfl⟩, H.integral_dens_high ⟨h2, h1.le⟩]; ring

/-- At almost every price level the tail of `F_{p,s}` is the unique maximizer of the layer loss. -/
theorem pointwise : ∀ᵐ t ∂(volume.restrict (Set.Ioo a 1)), ∀ q ∈ Set.Icc (0 : ℝ) 1,
    q ≠ tail (gapLaw a p s) t →
      ell n k lam (t * resDens n k lam p s t) ((t - a) * 0) (H.lottery.cdf t) q <
        ell n k lam (t * resDens n k lam p s t) ((t - a) * 0) (H.lottery.cdf t) (tail (gapLaw a p s) t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume s)]
    with t ht hts q hq hne
  rw [H.lottery_cdf ⟨ht.1.le, ht.2.le⟩]
  simp only [mul_zero]
  rcases lt_or_gt_of_ne hts with h1 | h1
  · rw [tail_gap_low H.has H.hs0 H.hs1 H.hp0 H.hp1 ht.1.le h1] at hne ⊢
    have e1 : resDens n k lam p s t = 0 := by unfold resDens; rw [if_neg (fun h2 => not_lt.2 h1.le h2.1)]
    have e2 : Kcdf n k lam p s t = lam / h n k p := by unfold Kcdf; rw [if_pos h1]
    rw [e1, e2, mul_zero]
    rcases eq_or_lt_of_le H.hp1 with h2 | h2
    · have : h n k p = 0 := by rw [h2]; unfold h; rw [D_one H.hkn]; simp
      rw [this, div_zero, h2]
      exact lamA_lt_one H.hk H.hkn H.hlam hq (h2 ▸ hne)
    · have h3 := h_pos H.hk H.hkn H.hp0 h2
      refine ell_lt_of_slope_zero H.hk H.hkn le_rfl (div_pos H.hlam h3) H.hp0 h2 ?_ hq hne
      unfold slope; field_simp; ring
  · have ht' : t ∈ Set.Ioo s 1 := ⟨h1, ht.2⟩
    rw [tail_gap_high H.has H.hs0 H.hs1 H.hp0 H.hp1 h1.le ht.2] at hne ⊢
    have hqm := H.q_mem ⟨h1, ht.2.le⟩
    refine ell_lt_of_slope_zero H.hk H.hkn le_rfl (H.K_mem ⟨h1, ht.2.le⟩).1 (H.y0.trans_le hqm.1)
      (hqm.2.trans_le H.hp1) ?_ hq hne
    have ht0 := (H.hs0.trans h1).ne'
    unfold slope resDens
    rw [if_pos ht']; field_simp; ring

/-- `F_{p,s}` is the unique worst law for the reserve distribution `K`. -/
theorem worst {F : Measure ℝ} (hF : IsLaw a 1 F) :
    lotLoss n k a 1 lam H.lottery F ≤ lotLoss n k a 1 lam H.lottery (gapLaw a p s) ∧
      (lotLoss n k a 1 lam H.lottery F = lotLoss n k a 1 lam H.lottery (gapLaw a p s) →
        F = gapLaw a p s) :=
  H.lottery_has.worst_of_pointwise H.ha1.le H.hkn.le H.isLaw H.pointwise hF

/-- Best revenue of a reserve against `F_{p,s}`. -/
theorem bracket (hs : s < 1) : n * D n k p * (a * gg n k p - p * s) = 0 := by
  rcases eq_or_lt_of_le H.hp1 with h1 | h1
  · rw [h1, D_one H.hkn]; ring
  · rcases (H.gap h1).2 with h2 | h2
    · rw [h2]; ring
    · exact absurd h2 hs.ne

theorem lottery_ae : ∀ᵐ t ∂H.lottery.KV, RV n k 1 (gapLaw a p s) t =
    A n k (p * s) + n * D n k p * (a * gg n k p - p * s) := by
  rw [H.lottery_has.eqV, ae_add_measure_iff]
  constructor
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    exact RV_gap_floor H.has H.hs0 H.hs1 H.hp0 H.hp1 H.hk H.hkn
  · rw [ae_withDensity_iff (H.dens_measurable.ennreal_ofReal)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht hne
    have ht' : t ∈ Set.Ioo s 1 := by
      by_contra h1; unfold resDens at hne; rw [if_neg h1] at hne; simp at hne
    rw [H.bracket (ht'.1.trans ht'.2), add_zero]
    exact RV_gap_high H.has H.hs0 H.hs1 H.hp0 H.hp1 ht.1 ht'.1.le ht'.2.le

/-- The value (C-6). -/
theorem loss_eq : lotLoss n k a 1 lam H.lottery (gapLaw a p s) =
    lam * Wd n k a (p * s) p - A n k (p * s) - n * D n k p * (a * gg n k p - p * s) := by
  haveI := reserve_prob _ H.lottery_KP
  have hk := H.hk
  have hkn := H.hkn
  rw [lotLoss_reserve _ H.lottery_KP, integral_congr_ae H.lottery_ae,
    Bench_gap H.has H.hs0 H.hs1 H.hp0 H.hp1 H.hkn.le (by omega)]
  simp; ring

end ResHyp

/-! ### Uniqueness of the reserve distribution (Appendix C.2) -/

theorem ae_atom {F : Measure ℝ} {P : ℝ → Prop} (hP : ∀ᵐ t ∂F, P t) {x : ℝ} (hx : 0 < F.real {x}) : P x := by
  by_contra hcon
  have h1 : F {t | ¬ P t} = 0 := hP
  have h2 : F {x} = 0 := measure_mono_null (by simpa using hcon) h1
  rw [measureReal_def, h2] at hx; simp at hx

theorem reserve_ext {ℓ ℓ' : Lottery a b} (h : ℓ.KP = 0) (h' : ℓ'.KP = 0)
    (hc : ∀ t ∈ Set.Icc a b, ℓ.cdf t = ℓ'.cdf t) : ℓ.KV = ℓ'.KV := by
  haveI := reserve_prob ℓ h
  haveI := reserve_prob ℓ' h'
  have hl : IsLaw a b ℓ.KV := ⟨inferInstance, by have := ℓ.supp; rwa [h, add_zero] at this⟩
  have hl' : IsLaw a b ℓ'.KV := ⟨inferInstance, by have := ℓ'.supp; rwa [h', add_zero] at this⟩
  refine law_ext_ae hl hl' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1 := hc t ⟨ht.1.le, ht.2.le⟩
  unfold Lottery.cdf at h1
  rw [h, h', add_zero, add_zero] at h1
  unfold tail
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, probReal_compl_eq_one_sub measurableSet_Iic, h1]

namespace ResHyp
variable (H : ResHyp n k lam a p s)
include H

/-- **Appendix C.2.** Any reserve distribution whose worst loss does not exceed the value has the CDF
`K` of Proposition C-2. -/
theorem cdf_unique (ℓ : Lottery a 1) (hKP : ℓ.KP = 0)
    (hopt : ∀ F ∈ Laws a 1, lotLoss n k a 1 lam ℓ F ≤ lotLoss n k a 1 lam H.lottery (gapLaw a p s)) :
    ∀ t ∈ Set.Icc a 1, ℓ.cdf t = Kcdf n k lam p s t := by
  have hk := H.hk
  have hkn := H.hkn
  have hF := H.isLaw
  haveI := hF.prob
  haveI := reserve_prob ℓ hKP
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle := fun t ht => RV_gap_le H.has H.hs0 H.hs1 H.hp0 H.hp1 H.hk H.hkn H.floor (t := t) ht
  have hrl := reserve_le (n := n) (k := k) (lam := lam) ℓ hKP hle
  have hval : lotLoss n k a 1 lam ℓ (gapLaw a p s) = lotLoss n k a 1 lam H.lottery (gapLaw a p s) := by
    refine le_antisymm (hopt _ hF) ?_
    have h2 := (reserve_le (n := n) (k := k) (lam := lam) H.lottery H.lottery_KP hle).1
    have h3 := H.loss_eq
    have h4 := Bench_gap H.has H.hs0 H.hs1 H.hp0 H.hp1 H.hkn.le (by omega : 1 ≤ n)
    rw [h4] at hrl; linarith [hrl.1]
  have hRVae := hrl.2 (by
    rw [hval, H.loss_eq, Bench_gap H.has H.hs0 H.hs1 H.hp0 H.hp1 H.hkn.le (by omega : 1 ≤ n)]; ring)
  obtain ⟨hvle, hvae⟩ := lotVar_worst (lam := lam) ℓ H.ha1.le H.hkn.le hF (fun F' hF' => (hopt F' hF').trans hval.ge)
  have hv1 : lotVar n k a 1 lam ℓ (gapLaw a p s) 1 = 0 := ae_atom hvae (by
    rw [gap_atom_one H.has H.hs0 H.hs1 H.hp0 H.hp1 H.ha1]; exact H.y0)
  have hcdf1 : ℓ.cdf 1 = 1 := by
    unfold Lottery.cdf
    have : (ℓ.KV + ℓ.KP) (Set.Iic 1) = 1 := by
      rw [prob_compl_eq_zero_iff measurableSet_Iic |>.symm]
      refine measure_mono_null (fun z hz => ?_) ℓ.supp
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_Icc, not_and] at hz ⊢
      exact fun _ => hz
    simp [measureReal_def, this]
  have hwt : ∀ t ∈ Set.Ioc s 1, wtail (gapLaw a p s) t < 1 := fun t ht => by
    rw [wtail_gap_high H.has H.hs0 H.hs1 H.hp0 H.hp1 (H.has.trans_lt ht.1) ht.1.le ht.2]
    exact (H.q_mem ht).2.trans_le H.hp1
  -- Step A: the CDF on `[s,1]`
  have hA : s < 1 → ∀ t ∈ Set.Icc s 1, ℓ.cdf t = Kcdf n k lam p s t := by
    intro hs
    have hz : ∀ᵐ t ∂(volume.restrict (Set.Ioo s 1)), lotVar n k a 1 lam ℓ (gapLaw a p s) t = 0 := by
      have h1 : ∀ᵐ t ∂(erLaw s 0), lotVar n k a 1 lam ℓ (gapLaw a p s) t = 0 := by
        have h2 := hvae
        unfold gapLaw mix at h2
        rw [ae_add_measure_iff] at h2
        refine (Measure.absolutelyContinuous_smul (c := ENNReal.ofReal (1 - (1 - p))) ?_).ae_le h2.1
        simpa using H.hp0
      have h3 := (ae_erLaw_imp H.hs0 zero_lt_one h1).2
      have e : erU s 0 = s := by unfold erU; ring
      rwa [e] at h3
    have hz0 := lotVar_eq_zero ℓ H.hk H.hkn H.hlam.le H.ha0 hvle H.has hz
    have hz1 : ∀ t ∈ Set.Icc s 1, lotVar n k a 1 lam ℓ (gapLaw a p s) t = 0 := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · rw [h1]; exact hv1
      · exact hz0 t ⟨ht.1, h1⟩
    obtain ⟨gV, gP, mV, mP, nV, nP, iV, iP, eV, eP, hode, hint⟩ :=
      exists_densities ℓ H.hk H.hkn H.hlam.le H.ha0 H.has H.hs1 hz1 hwt
    have hgP : ∀ᵐ t ∂(volume.restrict (Set.Ioc s 1)), gP t = 0 := by
      rw [hKP, Measure.restrict_zero] at eP
      have h1 := (withDensity_eq_zero_iff (by fun_prop)).1 eP.symm
      filter_upwards [h1] with t ht
      have : ENNReal.ofReal (gP t) = 0 := ht
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 this) (nP t)
    -- the reserve equation for `ℓ`
    set φ : ℝ → ℝ := fun t => (lam - h n k (p * s / t) * ℓ.cdf t) / t with hφ
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc s 1)), gV t + gP t = φ t := by
      filter_upwards [hode, hgP, ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with t h1 h2 ht hne
      have ht1 := lt_of_le_of_ne ht.2 hne
      have hq := H.q_mem ht
      have hq0 := H.y0.trans_le hq.1
      have hq1 := hq.2.trans_le H.hp1
      have ht0 := H.hs0.trans ht.1
      have hD := D_pos (n := n) H.hk hq0.le hq1
      unfold rhoF at h1
      rw [wtail_gap_high H.has H.hs0 H.hs1 H.hp0 H.hp1 (H.has.trans_lt ht.1) ht.1.le ht.2,
        tail_gap_high H.has H.hs0 H.hs1 H.hp0 H.hp1 ht.1.le ht1, h2, mul_zero, add_zero, dC,
        ← h_mul_D H.hk hq0.le hq1] at h1
      rw [h2, add_zero, hφ]
      beta_reduce
      rw [eq_div_iff ht0.ne']
      have h3 : (n : ℝ) * D n k (p * s / t) ≠ 0 := (mul_pos hn hD).ne'
      refine mul_left_cancel₀ h3 ?_
      linear_combination h1
    have hiφ : IntegrableOn φ (Set.Ioc s 1) := (iV.add iP).congr hae
    have hG : ∀ t ∈ Set.Icc s 1, ℓ.cdf t = ℓ.cdf s + ∫ z in s..t, φ z := by
      intro t ht
      rw [hint t ht, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hae)
    have hiiφ : IntervalIntegrable φ volume s 1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).2 hiφ
    have hGc : ContinuousOn ℓ.cdf (Set.Icc s 1) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hiiφ left_mem_uIcc
      rw [uIcc_of_le hs.le] at h1
      exact (continuousOn_const.add h1).congr hG
    have hφc : ContinuousOn φ (Set.Ioo s 1) :=
      (continuousOn_const.sub (H.continuousOn_h_ratio.mul (hGc.mono Ioo_subset_Icc_self))).div
        continuousOn_id fun t ht => (H.hs0.trans ht.1).ne'
    have hGd : ∀ t ∈ Set.Ioo s 1, HasDerivAt ℓ.cdf (φ t) t := by
      intro t ht
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hiiφ.mono_set (by rw [uIcc_of_le ht.1.le, uIcc_of_le hs.le]; exact Set.Icc_subset_Icc_right ht.2.le))
        (hφc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hφc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
      refine (h1.const_add (ℓ.cdf s)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz using hG z hz
    have hopen : ∀ t ∈ Set.Ioc s 1, ℓ.cdf t = Kcdf n k lam p s t := by
      intro t ht
      have hr : ∀ z ∈ Set.Icc t 1, HasDerivAt (fun t => p * s / t) (-(p * s / z) / z) z := fun z hz => by
        have := hasDerivAt_ratio (κ := p * s) (c := 0) (H.hs0.trans (ht.1.trans_le hz.1))
        simpa using this
      set E : ℝ → ℝ := fun z => D n k (p * s / z) * (ℓ.cdf z - Kcdf n k lam p s z)
      have hsub : Set.Icc t 1 ⊆ Set.Icc s 1 := Set.Icc_subset_Icc_left ht.1.le
      have hEc : ContinuousOn E (Set.Icc t 1) :=
        (continuous_D.comp_continuousOn fun z hz => (hr z hz).continuousAt.continuousWithinAt).mul
          ((hGc.mono hsub).sub (H.K_continuousOn.mono hsub))
      have hEd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := E) (f' := fun _ => 0) ht.2 hEc
        (fun z hz => ?_) intervalIntegrable_const
      · simp only [intervalIntegral.integral_zero, E, hcdf1, H.K_at_one, sub_self, mul_zero, zero_sub] at hEd
        have hq := H.q_mem ht
        have hD := (D_pos (n := n) H.hk (H.y0.trans_le hq.1).le (hq.2.trans_le H.hp1)).ne'
        have h2 := (mul_eq_zero.1 (neg_eq_zero.1 hEd.symm)).resolve_left hD
        linarith
      · have hz' : z ∈ Set.Ioo s 1 := ⟨ht.1.trans hz.1, hz.2⟩
        have hq := H.q_mem ⟨hz'.1, hz'.2.le⟩
        have hq0 := H.y0.trans_le hq.1
        have hz0 := (H.hs0.trans hz'.1).ne'
        refine (((hasDerivAt_D H.hk _).comp z (hr z ⟨hz.1.le, hz.2.le⟩)).mul
          ((hGd z hz').sub (H.hasDerivAt_K hz'))).congr_deriv ?_
        rw [dD_eq H.hk H.hkn hq0 (hq.2.trans_le H.hp1)]
        simp only [hφ, Function.comp, Pi.sub_apply]
        have h1 := H.hp0.ne'
        have h2 := H.hs0.ne'
        field_simp; ring
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · subst h1
      have t1 := ((hGc s ⟨le_rfl, hs.le⟩).mono Ioo_subset_Icc_self).tendsto
      have t2 := ((H.K_continuousOn s ⟨le_rfl, hs.le⟩).mono Ioo_subset_Icc_self).tendsto
      haveI : (𝓝[Set.Ioo s 1] s).NeBot := left_nhdsWithin_Ioo_neBot hs
      refine tendsto_nhds_unique t1 (t2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz using (hopen z ⟨hz.1, hz.2.le⟩).symm
    · exact hopen t ⟨h1, ht.2⟩
  -- Step B: below `s`
  intro t ht
  rcases le_or_gt s t with hst | hst
  · rcases eq_or_lt_of_le H.hs1 with h1 | h1
    · have : t = 1 := le_antisymm ht.2 (h1 ▸ hst)
      rw [this, hcdf1, H.K_at_one]
    · exact hA h1 t ⟨hst, ht.2⟩
  have hK : Kcdf n k lam p s t = lam / h n k p := by unfold Kcdf; rw [if_pos hst]
  rw [hK]
  -- upper bound `β`
  have hcs : ℓ.cdf s = lam / h n k p := by
    rcases eq_or_lt_of_le H.hs1 with h1 | h1
    · rw [H.beta_one h1, h1, hcdf1]
    · rw [hA h1 s ⟨le_rfl, h1.le⟩, H.K_at_s]
  have hup : ℓ.cdf t ≤ lam / h n k p := hcs ▸ ℓ.cdf_mono hst.le
  refine le_antisymm hup ?_
  rcases eq_or_lt_of_le H.hp1 with h1 | h1
  · have : h n k p = 0 := by rw [h1]; unfold h; rw [D_one H.hkn]; simp
    rw [this, div_zero]; exact (ℓ.cdf_mem t).1
  · have has := (H.gap h1).1
    have hhp := h_pos H.hk H.hkn H.hp0 h1
    have hDp := D_pos (n := n) H.hk H.hp0.le h1
    have hv0 : lotVar n k a 1 lam ℓ (gapLaw a p s) a = 0 := ae_atom hvae (by
      rw [gap_atom_floor H.has H.hs0 H.hs1 H.hp0 H.hp1 H.ha1]; linarith)
    -- no reserves inside the gap
    have hnull : ∀ᵐ z ∂ℓ.KV, ¬ (a < z ∧ z < s) := by
      filter_upwards [hRVae] with z hz1 hz2
      rw [RV_gap_low H.has H.hs0 H.hs1 H.hp0 H.hp1 hz2.1 hz2.2.le] at hz1
      have h3 := A_sub_C (n := n) (k := k) p
      have h4 : 0 < n * p * D n k p := mul_pos (mul_pos hn H.hp0) hDp
      have h5 := H.floor
      nlinarith [mul_pos (sub_pos.2 hz2.2) h4]
    have hconst : ∀ z ∈ Set.Ico a s, ℓ.cdf z = ℓ.cdf a := by
      intro z hz
      unfold Lottery.cdf
      rw [hKP, add_zero, ← Set.Iic_union_Ioc_eq_Iic hz.1,
        measureReal_union (show Disjoint (Set.Iic a) (Set.Ioc a z) from
          Set.disjoint_left.2 fun x h1 h2 => not_lt.2 h1 h2.1) measurableSet_Ioc]
      have : ℓ.KV.real (Set.Ioc a z) = 0 := by
        rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
        filter_upwards [hnull] with x hx hx2 using hx ⟨hx2.1, hx2.2.trans_lt hz.2⟩
      rw [this, add_zero]
    set m := (a + s) / 2
    have hm : m ∈ Set.Ioo a s := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have h2 := lotVar_sub (n := n) (k := k) (lam := lam) ℓ (F := gapLaw a p s) le_rfl hm.1.le (hm.2.le.trans H.hs1)
    have h3 := hvle m ⟨hm.1.le, hm.2.le.trans H.hs1⟩
    have e1 : ∫ z in Set.Ioc a m, z * (n * D n k (wtail (gapLaw a p s) z)) ∂ℓ.KV = 0 := by
      have : ℓ.KV (Set.Ioc a m) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hnull] with x hx hx2 using hx ⟨hx2.1, hx2.2.trans_lt hm.2⟩
      rw [Measure.restrict_eq_zero.2 this, integral_zero_measure]
    have e2 : ∫ z in a..m, (lam * (n * D n k (tail (gapLaw a p s) z)) -
        ℓ.cdf z * dC n k (tail (gapLaw a p s) z)) = (m - a) * (lam * (n * D n k p) - ℓ.cdf a * dC n k p) := by
      rw [intervalIntegral.integral_congr (g := fun _ => lam * (n * D n k p) - ℓ.cdf a * dC n k p)]
      · simp
      · intro z hz
        rw [uIcc_of_le hm.1.le] at hz
        beta_reduce
        rw [tail_gap_low H.has H.hs0 H.hs1 H.hp0 H.hp1 hz.1 (hz.2.trans_lt hm.2),
          hconst z ⟨hz.1, hz.2.trans_lt hm.2⟩]
    rw [hv0, e1, e2, hKP] at h2
    simp only [Measure.restrict_zero, integral_zero_measure, sub_zero] at h2
    rw [h2] at h3
    have h4 : lam * (n * D n k p) - ℓ.cdf a * dC n k p ≤ 0 := by
      by_contra h5; push Not at h5
      exact absurd h3 (not_le.2 (mul_pos (sub_pos.2 hm.1) h5))
    rw [dC, ← h_mul_D H.hk H.hp0.le h1] at h4
    rw [hconst t ⟨ht.1, hst⟩, div_le_iff₀ hhp]
    have h6 : 0 < n * D n k p := mul_pos hn hDp
    have h7 : n * D n k p * (lam - ℓ.cdf a * h n k p) ≤ 0 := by linarith
    by_contra h8; push Not at h8
    exact absurd h7 (not_le.2 (mul_pos h6 (by linarith)))

end ResHyp

/-! ### Theorem 4 and Proposition C-2 -/

open Classical in
/-- The column `p` of the table in Proposition C-2. -/
noncomputable def pR (n k : ℕ) (lam a : ℝ) : ℝ :=
  if a ≤ aLow n k lam then 1
  else if H : ∃ p, p ∈ Set.Ioo (pZero n k lam) 1 ∧ lam * Hcap n k (a * gg n k p) p = 1 then H.choose
  else pZero n k lam

/-- The column `s` of the table in Proposition C-2. -/
noncomputable def sR (n k : ℕ) (lam a : ℝ) : ℝ :=
  if a ≤ aLow n k lam then aLow n k lam
  else if a < aZero n k lam then a * gg n k (pR n k lam a) / pR n k lam a else 1

theorem pR_low (h : a ≤ aLow n k lam) : pR n k lam a = 1 := by unfold pR; rw [if_pos h]
theorem sR_low (h : a ≤ aLow n k lam) : sR n k lam a = aLow n k lam := by unfold sR; rw [if_pos h]

theorem pR_mid (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha : a ∈ Set.Ioo (aLow n k lam) (aZero n k lam)) :
    pR n k lam a ∈ Set.Ioo (pZero n k lam) 1 ∧ lam * Hcap n k (a * gg n k (pR n k lam a)) (pR n k lam a) = 1 := by
  have H := (mid_root hk hkn hlam ha).exists
  unfold pR; rw [if_neg (not_le.2 ha.1), dif_pos H]; exact H.choose_spec

theorem no_root_high (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1) (h : aZero n k lam ≤ a)
    (hp : p ∈ Set.Ioo (pZero n k lam) 1) : lam * Hcap n k (a * gg n k p) p < 1 := by
  have hp0 := pZero_spec hk hkn hlam
  have hgp := gg_pos (n := n) hk hkn hp0.1.1 hp0.1.2.le
  have ha0 : 0 < a := (hp0.1.1.trans (aZero_order hk hkn hlam).2.2.1).trans_le h
  have h1 : pZero n k lam ≤ a * gg n k (pZero n k lam) := by
    unfold aZero at h; rwa [div_le_iff₀ hgp] at h
  have h2 := mid_strictAnti hk hkn ha0 ha1 hp0.1.1 hp.1 hp.2.le
  rw [Hcap_of_ge h1, hp0.2, lt_div_iff₀ hlam] at h2
  linarith

theorem pR_high (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1) (h : aZero n k lam ≤ a) :
    pR n k lam a = pZero n k lam := by
  have ho := aZero_order (n := n) hk hkn hlam
  unfold pR
  rw [if_neg (not_le.2 (((ho.1.trans ho.2.1).trans ho.2.2.1).trans_le h)), dif_neg]
  rintro ⟨p, hp, h1⟩
  exact absurd h1 (no_root_high hk hkn hlam ha1 h hp).ne

theorem sR_mid (ha : a ∈ Set.Ioo (aLow n k lam) (aZero n k lam)) :
    sR n k lam a = a * gg n k (pR n k lam a) / pR n k lam a := by
  unfold sR; rw [if_neg (not_le.2 ha.1), if_pos ha.2]

theorem sR_high (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (h : aZero n k lam ≤ a) :
    sR n k lam a = 1 := by
  have ho := aZero_order (n := n) hk hkn hlam
  unfold sR
  rw [if_neg (not_le.2 (((ho.1.trans ho.2.1).trans ho.2.2.1).trans_le h)), if_neg (not_lt.2 h)]

/-- Every row of the table satisfies the conditions used in the proof. -/
theorem resHyp_table (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ResHyp n k lam a (pR n k lam a) (sR n k lam a) := by
  have ho := aZero_order (n := n) hk hkn hlam
  have hr := aLow_spec hk hkn hlam
  have hp0 := pZero_spec hk hkn hlam
  rcases le_or_gt a (aLow n k lam) with h1 | h1
  · rw [pR_low h1, sR_low h1]
    refine ⟨hk, hkn, hlam, ha0, ha1, one_pos, le_rfl, h1, hr.1.1, hr.1.2.le, ?_, ?_,
      fun h => absurd h (lt_irrefl _), by rw [one_mul]; exact hr.1.2⟩
    · rw [one_mul, Hcap_one hkn hr.1.2]; exact hr.2
    · rw [D_one hkn]; simp
  rcases lt_or_ge a (aZero n k lam) with h2 | h2
  · have hp := pR_mid hk hkn hlam ⟨h1, h2⟩
    rw [sR_mid ⟨h1, h2⟩]
    set p := pR n k lam a
    have hpp : 0 < p := hp0.1.1.trans hp.1.1
    have ha0' : 0 < a := hr.1.1.trans h1
    have hy : p * (a * gg n k p / p) = a * gg n k p := by field_simp
    have hlt := mid_root_lt hk hkn hlam hp.1 hp.2
    have hs1 : a * gg n k p / p < 1 := (div_lt_one hpp).2 hlt
    have has : a < a * gg n k p / p := by
      rw [lt_div_iff₀ hpp]; exact mul_lt_mul_of_pos_left (lt_gg hk hpp.le hp.1.2) ha0'
    refine ⟨hk, hkn, hlam, ha0, ha1, hpp, hp.1.2.le, has.le, ha0'.trans has, hs1.le, by rw [hy]; exact hp.2,
      by rw [hy]; simp, fun _ => ⟨has, Or.inl hy⟩, by rw [hy]; exact hlt.trans hp.1.2⟩
  · rw [pR_high hk hkn hlam ha1 h2, sR_high hk hkn hlam h2]
    have hgp := gg_pos (n := n) hk hkn hp0.1.1 hp0.1.2.le
    refine ⟨hk, hkn, hlam, ha0, ha1, hp0.1.1, hp0.1.2.le, ha1.le, one_pos, le_rfl, ?_, ?_,
      fun _ => ⟨ha1, Or.inr rfl⟩, by rw [mul_one]; exact hp0.1.2⟩
    · rw [mul_one, Hcap_of_ge le_rfl, hp0.2]; field_simp
    · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (D_nonneg hp0.1.1.le hp0.1.2.le)) ?_
      unfold aZero at h2; rw [div_le_iff₀ hgp] at h2; linarith

/-- The worst law `F_{p,s}` of Theorem 4. -/
noncomputable def FR (n k : ℕ) (lam a : ℝ) : Measure ℝ := gapLaw a (pR n k lam a) (sR n k lam a)

/-- The value (C-6). -/
noncomputable def VR (n k : ℕ) (lam a : ℝ) : ℝ :=
  lam * Wd n k a (pR n k lam a * sR n k lam a) (pR n k lam a) - A n k (pR n k lam a * sR n k lam a)
    - n * D n k (pR n k lam a) * max (a * gg n k (pR n k lam a) - pR n k lam a * sR n k lam a) 0

/-- The positive part in (C-6) is attained by its argument or multiplied by `D(1)=0`. -/
theorem VR_eq (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    VR n k lam a =
      lam * Wd n k a (pR n k lam a * sR n k lam a) (pR n k lam a) - A n k (pR n k lam a * sR n k lam a)
        - n * D n k (pR n k lam a) * (a * gg n k (pR n k lam a) - pR n k lam a * sR n k lam a) := by
  have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
  have hf := H.floor
  unfold VR
  rcases le_total 0 (a * gg n k (pR n k lam a) - pR n k lam a * sR n k lam a) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h]
    have hn : 0 ≤ (n : ℝ) * D n k (pR n k lam a) :=
      mul_nonneg (Nat.cast_nonneg _) (D_nonneg H.hp0.le H.hp1)
    have := le_antisymm hf (mul_nonpos_of_nonneg_of_nonpos hn h)
    linarith

/-- The class value of a reserve lottery, in terms of `lotLoss`. -/
theorem loss_reserve_mem (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hkn : k ≤ n) {F : Measure ℝ} (hF : IsLaw a 1 F)
    {R : ℝ} (hR : ∀ s ∈ Set.Icc a 1, RV n k 1 F s ≤ R) {M : Mechanism n k a 1} (hM : M ∈ randReserve n k a 1) :
    ((lam * Bench n k F - R : ℝ) : EReal) ≤ loss lam M F := by
  obtain ⟨ha, hab, hkn', ℓ, hKP, rfl⟩ := hM
  haveI := hF.prob
  rw [loss_lottery ha hab hkn' ℓ lam hF, EReal.coe_le_coe_iff]
  exact (reserve_le ℓ hKP hR).1

/-- **Theorem 4 (optimal random reserve) with Proposition C-2.** With `p,s` from the table, the reserve distribution
with CDF `K` and the law `F_{p,s}` form a saddle point in the class of common random reserves. The
reserve law and its worst-case marginal are unique, and the value is (C-6). -/
theorem theorem4 (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let p := pR n k lam a
    let s := sR n k lam a
    IsLaw a 1 (FR n k lam a) ∧
    (∃ ℓ : Lottery a 1, ℓ.KP = 0 ∧ (∀ t ∈ Set.Icc a 1, ℓ.cdf t = Kcdf n k lam p s t) ∧
      let M := (lotteryAuction ha0 ha1.le hkn.le ℓ).toMechanism
      IsOptimal lam (randReserve n k a 1) M ∧
      (∀ F ∈ Laws a 1, loss lam M F ≤ loss lam M (FR n k lam a)) ∧
      loss lam M (FR n k lam a) = ((VR n k lam a : ℝ) : EReal) ∧
      (∀ M' ∈ randReserve n k a 1, loss lam M (FR n k lam a) ≤ loss lam M' (FR n k lam a)) ∧
      (∀ F ∈ Laws a 1, loss lam M F = ((VR n k lam a : ℝ) : EReal) → F = FR n k lam a) ∧
      ∀ ℓ' : Lottery a 1, ℓ'.KP = 0 →
        IsOptimal lam (randReserve n k a 1) (lotteryAuction (n := n) ha0 ha1.le hkn.le ℓ').toMechanism →
          ℓ'.KV = ℓ.KV) ∧
    value lam (randReserve n k a 1) = ((VR n k lam a : ℝ) : EReal) := by
  intro p s
  have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
  have hF : IsLaw a 1 (FR n k lam a) := H.isLaw
  haveI := hF.prob
  have hVR : lotLoss n k a 1 lam H.lottery (FR n k lam a) = VR n k lam a :=
    H.loss_eq.trans (VR_eq hk hkn hlam ha0 ha1).symm
  have hmem : (lotteryAuction (n := n) ha0 ha1.le hkn.le H.lottery).toMechanism ∈ randReserve n k a 1 :=
    ⟨ha0, ha1.le, hkn.le, _, H.lottery_KP, rfl⟩
  have hup : ∀ F ∈ Laws a 1, loss lam (lotteryAuction ha0 ha1.le hkn.le H.lottery).toMechanism F ≤
      ((VR n k lam a : ℝ) : EReal) := fun F hF' => by
    rw [loss_lottery ha0 _ hkn.le _ lam hF', EReal.coe_le_coe_iff, ← hVR]; exact (H.worst hF').1
  have hR := fun t ht => RV_gap_le H.has H.hs0 H.hs1 H.hp0 H.hp1 H.hk H.hkn H.floor (t := t) ht
  have hlow : ∀ M' ∈ randReserve n k a 1, ((VR n k lam a : ℝ) : EReal) ≤ loss lam M' (FR n k lam a) := by
    intro M' hM'
    have h1 := loss_reserve_mem (lam := lam) ha0 ha1.le hkn.le H.isLaw hR hM'
    rw [Bench_gap H.has H.hs0 H.hs1 H.hp0 H.hp1 hkn.le (by omega : 1 ≤ n)] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [EReal.coe_eq_coe_iff, VR_eq hk hkn hlam ha0 ha1]; ring
  have hsv := saddle_value hmem hF hup hlow
  have hstar : loss lam (lotteryAuction ha0 ha1.le hkn.le H.lottery).toMechanism (FR n k lam a) =
      ((VR n k lam a : ℝ) : EReal) := (hsv.2.2.2 _ hsv.2.2.1).1
  refine ⟨hF, ⟨H.lottery, H.lottery_KP, fun t ht => H.lottery_cdf ht, hsv.2.2.1,
    fun F hF' => (hup F hF').trans hstar.ge, hstar, fun M' hM' => hstar.le.trans (hlow M' hM'),
    fun F hF' he => ?_, fun ℓ' hKP' hopt => ?_⟩, hsv.1⟩
  · rw [loss_lottery ha0 _ hkn.le _ lam hF', EReal.coe_eq_coe_iff, ← hVR] at he
    exact (H.worst hF').2 he
  · refine reserve_ext hKP' H.lottery_KP fun t ht => ?_
    rw [H.lottery_cdf ht]
    refine H.cdf_unique ℓ' hKP' (fun F hF' => ?_) t ht
    have h1 := (le_iSup₂ (f := fun F' (_ : F' ∈ Laws a 1) =>
      loss lam (lotteryAuction (n := n) ha0 ha1.le hkn.le ℓ').toMechanism F') F hF').trans
        (hopt.2.trans hsv.1).le
    rw [loss_lottery ha0 _ hkn.le _ lam hF', EReal.coe_le_coe_iff] at h1
    exact h1.trans hVR.ge

/-- In the low regime the common reserve attains the unrestricted value. -/
theorem VR_low (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) (h : a ≤ aLow n k lam) :
    VR n k lam a = Vopt n k lam a := by
  obtain ⟨e1, -, e3⟩ := table_low (a := a) hk hkn hlam h
  rw [VR_eq hk hkn hlam ha0 ha1]
  unfold Vopt Wd W
  rw [pR_low h, sR_low h, e1, e3, D_one hkn, L_one, I_one]; ring_nf

/-- In the high regime no reserve is optimal. -/
theorem VR_high (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) (h : aZero n k lam ≤ a) :
    VR n k lam a = Va n k lam a := by
  have hp0 := pZero_spec hk hkn hlam
  rw [VR_eq hk hkn hlam ha0 ha1]
  unfold Va Wd B
  rw [pR_high hk hkn hlam ha1 h, sR_high hk hkn hlam h, mul_one, sub_self, mul_zero, add_zero]
  have h1 := A_sub_C (n := n) (k := k) (pZero n k lam)
  have h2 := n_mul_L (k := k) hkn.le (by omega) (pZero n k lam)
  have hD := (D_pos (n := n) hk hp0.1.1.le hp0.1.2).ne'
  have h3 : D n k (pZero n k lam) * gg n k (pZero n k lam) =
      pZero n k lam * D n k (pZero n k lam) + L n k (pZero n k lam) := by unfold gg; field_simp
  linear_combination (lam * a - a) * h2 - (n : ℝ) * a * h3 + (a - 1) * h1

end RMUA
