import RobustMultiUnitAuctions.Lotteries

/-!
# Proposition B-1: optimal lotteries (Appendix B.3)
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a x c lam : ℝ}

theorem AP_one (hkn : k < n) : AP n k 1 = k := by
  unfold AP; rw [binE_one]; unfold bfun; rw [if_neg (by omega)]

theorem AP_lt (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : AP n k q < k := by
  have hA : A n k q < k := by
    rw [← A_one hkn.le]; exact A_strictMonoOn hk (by omega) ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1
  rw [AP_eq hkn.le h1, div_lt_iff₀ (sub_pos.2 h1)]; linarith

namespace ThrHyp
variable (H : ThrHyp n k lam a x c)
include H

/-- `ck+(1-c)A(x)`, the largest revenue under `F⋆`. -/
theorem RV_star_low {s : ℝ} (hs : s ∈ Set.Icc a (erU x c)) :
    RV n k 1 (erLaw x c) s = c * k + (1 - c) * A n k x ∧ RP n k a 1 (erLaw x c) s = c * k + (1 - c) * A n k x := by
  haveI := (isLaw_erLaw H.hx H.hx1.le H.hc H.ha).prob
  have hu := H.u_lt_one
  have h1 : wtail (erLaw x c) s = 1 := by
    rcases hs.2.eq_or_lt with h | h
    · rw [h, wtail_erLaw H.hx H.hx1.le H.hc ⟨le_rfl, hu.le⟩, qs_u H.hx H.hc]
    · refine le_antisymm measureReal_le_one ?_
      rw [← tail_erLaw_low H.hx H.hx1.le H.hc h.le (h.trans hu)]
      exact measureReal_mono Ioi_subset_Ici_self
  have hii := fun p q => intervalIntegrable_comp_tail (erLaw x c) (continuous_C (n := n) (k := k)) p q
  have h2 : ∫ t in s..(erU x c), C n k (tail (erLaw x c) t) = (erU x c - s) * k := by
    rw [intervalIntegral.integral_congr (g := fun _ => (k : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hs.2] at ht
      beta_reduce
      rw [tail_erLaw_low H.hx H.hx1.le H.hc ht.2 (ht.2.trans_lt hu), C_one H.hkn]
  have h3 := integral_C_erLaw (n := n) (k := k) H.hx H.hx1.le H.hc ⟨le_rfl, hu.le⟩
  rw [qs_u H.hx H.hc, A_one H.hkn.le] at h3
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hii s (erU x c)) (hii (erU x c) 1)
  unfold RV RP
  rw [h1, A_one H.hkn.le, AP_one H.hkn, ← h4, h2, h3]
  constructor <;> ring

theorem RV_star_high {s : ℝ} (hs : s ∈ Set.Ioc (erU x c) 1) :
    RV n k 1 (erLaw x c) s = c * k + (1 - c) * A n k x - c * (k - A n k (qs x c s)) ∧
    RP n k a 1 (erLaw x c) s = c * k + (1 - c) * A n k x - (erU x c - a) * (k - AP n k (qs x c s)) := by
  have hs' : s ∈ Set.Icc (erU x c) 1 := ⟨hs.1.le, hs.2⟩
  refine ⟨by rw [RV_erLaw H.hx H.hx1.le H.hc hs']; ring, ?_⟩
  have h1 := RP_erLaw H.hx H.hx1.le H.hc H.hkn.le hs'
  unfold RP at h1 ⊢
  rw [wtail_erLaw H.hx H.hx1.le H.hc hs'] at h1 ⊢
  linarith

theorem q_lt_one {s : ℝ} (hs : s ∈ Set.Ioc (erU x c) 1) : qs x c s ∈ Set.Ico x 1 := by
  refine ⟨(H.qmem' ⟨hs.1.le, hs.2⟩).1, ?_⟩
  have := qs_strictAntiOn H.hx H.hc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs.1.le) hs.1
  rwa [qs_u H.hx H.hc] at this

theorem gaps {s : ℝ} (hs : s ∈ Set.Ioc (erU x c) 1) : A n k (qs x c s) < k ∧ AP n k (qs x c s) < k := by
  have hq := H.q_lt_one hs
  have h0 := H.hx.le.trans hq.1
  refine ⟨?_, AP_lt H.hk H.hkn h0 hq.2⟩
  rw [← A_one (n := n) (k := k) H.hkn.le]
  exact A_strictMonoOn H.hk (by have := H.hkn; omega) ⟨h0, hq.2.le⟩ ⟨zero_le_one, le_rfl⟩ hq.2

/-- **Necessity**: a lottery whose worst loss does not exceed `Ψ` solves the control equation. -/
theorem control_of_optimal (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (ℓ : Lottery a 1)
    (hopt : ∀ F ∈ Laws a 1, lotLoss n k a 1 lam ℓ F ≤ psi n k lam x c) :
    ∃ gV gP, Control n k lam x c ℓ gV gP := by
  have hk := H.hk
  have hkn := H.hkn
  have hu1 := H.u_lt_one
  have ha1 : a ≤ 1 := H.ha.trans hu1.le
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hF := isLaw_erLaw H.hx H.hx1.le H.hc H.ha
  haveI := hF.prob
  set F := erLaw x c
  have hval : lotLoss n k a 1 lam ℓ F = psi n k lam x c := by
    refine le_antisymm (hopt F hF) ?_
    have := psi_le_loss (lotteryAuction ha0 ha1 hkn.le ℓ).toMechanism hkn.le ha0 H.hx H.hx1.le hc0 H.hc H.ha lam
    rwa [loss_lottery ha0 ha1 hkn.le ℓ lam hF, EReal.coe_le_coe_iff] at this
  -- revenue is maximal for almost every threshold
  set R := c * k + (1 - c) * A n k x
  have hRV : ∀ s ∈ Set.Icc a 1, RV n k 1 F s ≤ R ∧ RP n k a 1 F s ≤ R := fun s hs => by
    rcases le_or_gt s (erU x c) with h | h
    · obtain ⟨e1, e2⟩ := H.RV_star_low ⟨hs.1, h⟩
      exact ⟨e1.le, e2.le⟩
    · obtain ⟨e1, e2⟩ := H.RV_star_high ⟨h, hs.2⟩
      obtain ⟨g1, g2⟩ := H.gaps ⟨h, hs.2⟩
      change RV n k 1 (erLaw x c) s ≤ _ ∧ RP n k a 1 (erLaw x c) s ≤ _
      rw [e1, e2]
      exact ⟨by linarith [mul_nonneg hc0 (sub_pos.2 g1).le],
        by linarith [mul_nonneg (sub_nonneg.2 H.ha) (sub_pos.2 g2).le]⟩
  have iV : Integrable (RV n k 1 F) ℓ.KV := by
    have h1 := (integrable_wtail_comp ℓ.suppV F (continuous_A (n := n) (k := k)) 0).add
      (integrable_tail_integral (n := n) (k := k) ℓ.suppV F)
    refine h1.congr (Eventually.of_forall fun s => ?_)
    simp [RV]
  have iP : Integrable (RP n k a 1 F) ℓ.KP := by
    have h1 := ((integrable_const (k * a : ℝ)).add (integrable_wtail_comp ℓ.suppP F
      (continuous_AP (n := n) (k := k)) a)).add (integrable_tail_integral (n := n) (k := k) ℓ.suppP F)
    refine h1.congr (Eventually.of_forall fun s => ?_)
    simp [RP]
  have hmass : ℓ.KV.real Set.univ + ℓ.KP.real Set.univ = 1 := by
    rw [← measureReal_add_apply]; exact probReal_univ
  have jV : 0 ≤ ∫ s, (R - RV n k 1 F s) ∂ℓ.KV :=
    integral_nonneg_of_ae (ℓ.suppV.mono fun s hs => sub_nonneg.2 (hRV s hs).1)
  have jP : 0 ≤ ∫ s, (R - RP n k a 1 F s) ∂ℓ.KP :=
    integral_nonneg_of_ae (ℓ.suppP.mono fun s hs => sub_nonneg.2 (hRV s hs).2)
  have jsum : ∫ s, (R - RV n k 1 F s) ∂ℓ.KV + ∫ s, (R - RP n k a 1 F s) ∂ℓ.KP = 0 := by
    rw [integral_sub (integrable_const _) iV, integral_sub (integrable_const _) iP, integral_const, integral_const,
      smul_eq_mul, smul_eq_mul]
    have h1 := hval
    unfold lotLoss at h1
    rw [Bench_erLaw H.hx H.hx1.le H.hc hkn.le H.ha, psi] at h1
    linear_combination h1 + R * hmass
  have eV := (integral_eq_zero_iff_of_nonneg_ae (ℓ.suppV.mono fun s hs => sub_nonneg.2 (hRV s hs).1)
    ((integrable_const _).sub iV)).1 (by linarith)
  have eP := (integral_eq_zero_iff_of_nonneg_ae (ℓ.suppP.mono fun s hs => sub_nonneg.2 (hRV s hs).2)
    ((integrable_const _).sub iP)).1 (by linarith)
  have zV : c ≠ 0 → ℓ.KV (Set.Ioc (erU x c) 1) = 0 := fun hc => by
    refine measure_mono_null (fun s hs => ?_) (ae_iff.1 eV)
    simp only [Set.mem_setOf_eq, Pi.zero_apply]
    rw [(H.RV_star_high hs).1]
    have := mul_pos (lt_of_le_of_ne hc0 (Ne.symm hc)) (sub_pos.2 (H.gaps hs).1)
    simp only [R]; intro h; linarith
  have zP : a ≠ erU x c → ℓ.KP (Set.Ioc (erU x c) 1) = 0 := fun hc => by
    refine measure_mono_null (fun s hs => ?_) (ae_iff.1 eP)
    simp only [Set.mem_setOf_eq, Pi.zero_apply]
    rw [(H.RV_star_high hs).2]
    have := mul_pos (sub_pos.2 (lt_of_le_of_ne H.ha hc)) (sub_pos.2 (H.gaps hs).2)
    simp only [R]; intro h; linarith
  -- the first-order condition
  obtain ⟨hvle, hvae⟩ := lotVar_worst (lam := lam) ℓ ha1 hkn.le hF (fun F' hF' => (hopt F' hF').trans hval.ge)
  obtain ⟨hv1, hv2⟩ := ae_erLaw_imp H.hx H.hc hvae
  have hz0 := lotVar_eq_zero ℓ hk hkn H.hlam.le ha0 hvle H.ha hv2
  have hz : ∀ t ∈ Set.Icc (erU x c) 1, lotVar n k a 1 lam ℓ F t = 0 := fun t ht => by
    rcases ht.2.eq_or_lt with h | h
    · rw [h]; exact hv1
    · exact hz0 t ⟨ht.1, h⟩
  have hw : ∀ t ∈ Set.Ioc (erU x c) 1, wtail F t < 1 := fun t ht => by
    rw [wtail_erLaw H.hx H.hx1.le H.hc ⟨ht.1.le, ht.2⟩]; exact (H.q_lt_one ht).2
  obtain ⟨gV, gP, mV, mP, nV, nP, iV', iP', rV, rP, hctl, -⟩ :=
    exists_densities ℓ hk hkn H.hlam.le ha0 H.ha hu1.le hz hw
  have hsub : volume.restrict (Set.Ioo (erU x c) 1) ≤ volume.restrict (Set.Ioc (erU x c) 1) :=
    Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl
  have null : ∀ {g : ℝ → ℝ} {K : Measure ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      K.restrict (Set.Ioc (erU x c) 1) =
        (volume.restrict (Set.Ioc (erU x c) 1)).withDensity (fun t => ENNReal.ofReal (g t)) →
      K (Set.Ioc (erU x c) 1) = 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)), g t = 0 := by
    intro g K hg hg0 hK hK0
    rw [Measure.restrict_eq_zero.2 hK0] at hK
    have h1 := (withDensity_eq_zero_iff (by fun_prop)).1 hK.symm
    refine ae_mono hsub (h1.mono fun t ht => ?_)
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 ht) (hg0 t)
  have key : ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)),
      (t - c) * (gV t + gam n k (qs x c t) * gP t) + h n k (qs x c t) * ℓ.cdf t = lam := by
    have hV : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)), z * gV z = (z - c) * gV z := by
      by_cases hc : c = 0
      · exact Eventually.of_forall fun z => by rw [hc, sub_zero]
      · filter_upwards [null mV nV rV (zV hc)] with z hz; rw [hz]; ring
    have hP : ∀ᵐ z ∂(volume.restrict (Set.Ioo (erU x c) 1)),
        (z - a) * gP z = (z - c) * (1 - qs x c z) * gP z := by
      by_cases hc : a = erU x c
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        have h3 : z - a = (z - c) * (1 - qs x c z) := by
          have := (H.tc_pos hz.1.le).ne'
          rw [hc]; unfold erU qs; field_simp; ring
        rw [h3]
      · filter_upwards [null mP nP rP (zP hc)] with z hz; rw [hz]; ring
    filter_upwards [hV, hP, ae_mono hsub hctl, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 ht
    have hq := H.qmem ht
    have e1 : wtail F t = qs x c t := wtail_erLaw H.hx H.hx1.le H.hc ⟨ht.1.le, ht.2.le⟩
    have e2 : tail F t = qs x c t := tail_erLaw_high H.hx H.hx1.le H.hc ht.1.le ht.2
    have hD := D_pos (n := n) hk hq.1.le hq.2
    have h1q := (sub_pos.2 hq.2).ne'
    unfold rhoF at h3
    rw [e1, e2, dAP_eq hkn.le (by omega) hq.2, AP_deriv_eq hk hq.1.le hq.2, dC, ← h_mul_D hk hq.1.le hq.2] at h3
    have h4 : (n * D n k (qs x c t)) * ((t - c) * (gV t + gam n k (qs x c t) * gP t) +
        h n k (qs x c t) * ℓ.cdf t) = (n * D n k (qs x c t)) * lam := by
      have h5 : (t - a) * (n * D n k (qs x c t) * (gam n k (qs x c t) / (1 - qs x c t))) * gP t =
          n * D n k (qs x c t) * gam n k (qs x c t) * ((t - c) * gP t) := by
        calc _ = n * D n k (qs x c t) * (gam n k (qs x c t) / (1 - qs x c t)) * ((t - a) * gP t) := by ring
          _ = _ := by rw [h2]; field_simp
      have h6 : t * (n * D n k (qs x c t)) * gV t = n * D n k (qs x c t) * ((t - c) * gV t) := by
        rw [← h1]; ring
      rw [h5, h6] at h3
      linear_combination h3
    exact mul_left_cancel₀ (mul_pos hn hD).ne' h4
  -- no mass at or below `u`
  have hK0 : ℓ.cdf (erU x c) = 0 := by
    by_contra hne
    have hpos : 0 < ℓ.cdf (erU x c) := lt_of_le_of_ne (ℓ.cdf_mem _).1 (Ne.symm hne)
    have h3 : Tendsto (qs x c) (𝓝[>] (erU x c)) (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := (hasDerivAt_qs H.hx H.hc (t := erU x c) le_rfl).continuousAt.tendsto
        rw [qs_u H.hx H.hc] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hu1] with t ht using (H.qmem ht).2
    have h4 := ((tendsto_h_atTop hk hkn).comp h3).eventually_gt_atTop (lam / ℓ.cdf (erU x c))
    obtain ⟨v, hv, hv2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (h4.and (Ioo_mem_nhdsGT hu1))
    have h5 : volume (Set.Ioo (erU x c) v ∩ Set.Ioo (erU x c) 1) ≠ 0 := by
      rw [Set.Ioo_inter_Ioo, max_self, Real.volume_Ioo]
      simpa using ⟨hv, hu1⟩
    have h6 : ∃ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)), t ∈ Set.Ioo (erU x c) v := by
      rw [frequently_ae_iff]
      change volume.restrict _ (Set.Ioo (erU x c) v) ≠ 0
      rwa [Measure.restrict_apply measurableSet_Ioo]
    obtain ⟨t, ht, h7⟩ := (h6.and_eventually key).exists
    obtain ⟨h8, h9⟩ := hv2 ht
    simp only [Function.comp] at h8
    rw [div_lt_iff₀ hpos] at h8
    have hq := H.qmem h9
    have h10 := mul_le_mul_of_nonneg_left (ℓ.cdf_mono ht.1.le) (h_pos hk hkn hq.1 hq.2).le
    have h11 : 0 ≤ (t - c) * (gV t + gam n k (qs x c t) * gP t) :=
      mul_nonneg (H.tc_pos h9.1.le).le (add_nonneg (nV t) (mul_nonneg (gam_pos hk hkn hq.1.le hq.2).le (nP t)))
    linarith
  have hKn : (ℓ.KV + ℓ.KP) (Set.Iic (erU x c)) = 0 := by
    unfold Lottery.cdf at hK0
    rwa [measureReal_eq_zero_iff] at hK0
  have hout : (ℓ.KV + ℓ.KP) (Set.Ioc (erU x c) 1)ᶜ = 0 := by
    refine measure_mono_null (fun t ht => ?_) (measure_union_null hKn ℓ.supp)
    by_cases h1 : t ≤ erU x c
    · exact Or.inl h1
    · exact Or.inr fun h2 => ht ⟨not_le.1 h1, h2.2⟩
  rw [Measure.add_apply, add_eq_zero] at hout
  classical
  have rep : ∀ {g : ℝ → ℝ} {K : Measure ℝ}, Measurable g → K (Set.Ioc (erU x c) 1)ᶜ = 0 →
      K.restrict (Set.Ioc (erU x c) 1) =
        (volume.restrict (Set.Ioc (erU x c) 1)).withDensity (fun t => ENNReal.ofReal (g t)) →
      K = (volume.restrict (Set.Ioo a 1)).withDensity
        fun t => ENNReal.ofReal ((Set.Ioo (erU x c) 1).indicator g t) := by
    intro g K hg hK hr
    have e1 : (fun t => ENNReal.ofReal ((Set.Ioo (erU x c) 1).indicator g t)) =
        (Set.Ioo (erU x c) 1).indicator fun t => ENNReal.ofReal (g t) := by
      ext t; unfold Set.indicator; split_ifs <;> simp
    rw [e1, withDensity_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.2 (Set.Ioo_subset_Ioo_left H.ha), restrict_Ioo_eq_restrict_Ioc, ← hr,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hK)]
  have intg : ∀ {g : ℝ → ℝ}, IntegrableOn g (Set.Ioc (erU x c) 1) →
      IntegrableOn ((Set.Ioo (erU x c) 1).indicator g) (Set.Ioo a 1) := fun hg =>
    ((integrable_indicator_iff measurableSet_Ioo).2 (hg.mono_set Set.Ioo_subset_Ioc_self)).integrableOn
  refine ⟨(Set.Ioo (erU x c) 1).indicator gV, (Set.Ioo (erU x c) 1).indicator gP,
    ⟨le_rfl, mV.indicator measurableSet_Ioo, mP.indicator measurableSet_Ioo,
      Set.indicator_nonneg fun t _ => nV t, Set.indicator_nonneg fun t _ => nP t, intg iV', intg iP',
      by rw [ENNReal.ofReal_zero, zero_smul, zero_add]; exact rep mV hout.1 rV, rep mP hout.2 rP⟩,
    fun t ht => ⟨Set.indicator_of_notMem ht _, Set.indicator_of_notMem ht _⟩, ?_⟩
  filter_upwards [key, ae_restrict_mem measurableSet_Ioo] with t h1 ht
  rwa [Set.indicator_of_mem ht, Set.indicator_of_mem ht]

/-- In an outer regime the control equation has at most one solution. -/
theorem control_unique {ℓ ℓ' : Lottery a 1} {gV gP gV' gP' : ℝ → ℝ} (Co : Control n k lam x c ℓ gV gP)
    (Co' : Control n k lam x c ℓ' gV' gP') (ho : Theta n k lam x = 0 ∨ Delta n k lam x = 0) :
    ℓ.KV = ℓ'.KV ∧ ℓ.KP = ℓ'.KP := by
  have hcdf : ∀ t ∈ Set.Ioo (erU x c) 1, ℓ.cdf t = ℓ'.cdf t := fun t ht => by
    obtain ⟨a1, a2, a3, a4⟩ := H.cdf_bounds Co ht
    obtain ⟨b1, b2, b3, b4⟩ := H.cdf_bounds Co' ht
    rcases ho with h | h
    · rw [h, zero_div, add_zero] at a4 b4
      exact (le_antisymm a4 a1).trans (le_antisymm b4 b1).symm
    · unfold GP at a2 b2
      rw [h, zero_div, sub_zero] at a2 b2
      exact (le_antisymm a3 a2).trans (le_antisymm b3 b2).symm
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)), gV t = gV' t ∧ gP t = gP' t := by
    rcases ho with h | h
    · filter_upwards [H.gP_zero Co h, H.gP_zero Co' h, Co.ctl, Co'.ctl, ae_restrict_mem measurableSet_Ioo]
        with t h1 h2 h3 h4 ht
      refine ⟨?_, by rw [h1, h2]⟩
      rw [h1] at h3; rw [h2, ← hcdf t ht] at h4
      exact mul_left_cancel₀ (H.tc_pos ht.1.le).ne' (by linarith)
    · filter_upwards [H.gV_zero Co h, H.gV_zero Co' h, Co.ctl, Co'.ctl, ae_restrict_mem measurableSet_Ioo]
        with t h1 h2 h3 h4 ht
      refine ⟨by rw [h1, h2], ?_⟩
      rw [h1] at h3; rw [h2, ← hcdf t ht] at h4
      have hq := H.qmem ht
      exact mul_left_cancel₀ (mul_pos (H.tc_pos ht.1.le) (gam_pos H.hk H.hkn hq.1.le hq.2)).ne' (by linarith)
  rw [ae_restrict_iff' measurableSet_Ioo] at hae
  have ext : ∀ {g g' : ℝ → ℝ}, (∀ᵐ t, g t = g' t) →
      (volume.restrict (Set.Ioo a 1)).withDensity (fun t => ENNReal.ofReal (g t)) =
      (volume.restrict (Set.Ioo a 1)).withDensity (fun t => ENNReal.ofReal (g' t)) := fun hg =>
    withDensity_congr_ae (ae_restrict_of_ae (hg.mono fun t ht => by beta_reduce; rw [ht]))
  rw [Co.has.eqV, Co'.has.eqV, Co.has.eqP, Co'.has.eqP]
  constructor
  · congr 1
    refine ext (hae.mono fun t ht => ?_)
    by_cases h : t ∈ Set.Ioo (erU x c) 1
    · exact (ht h).1
    · rw [(Co.low t h).1, (Co'.low t h).1]
  · refine ext (hae.mono fun t ht => ?_)
    by_cases h : t ∈ Set.Ioo (erU x c) 1
    · exact (ht h).2
    · rw [(Co.low t h).2, (Co'.low t h).2]

/-- The lottery of Theorem 1 solves the control equation, with the smallest CDF. -/
theorem control_thr {S : Set ℝ} (hS : FormatRule n k lam x c S) :
    Control n k lam x c (thrLottery H hS) (dV n k lam x c S) (dP n k lam x c S) := by
  refine ⟨H.has hS, fun t ht => ?_, ?_⟩
  · unfold dV dP; rw [if_neg fun h => ht h.1, if_neg fun h => ht h.1]; exact ⟨rfl, rfl⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hq := H.qmem ht
    have h0 := (H.tc_pos ht.1.le).ne'
    have hg := (gam_pos H.hk H.hkn hq.1.le hq.2).ne'
    rw [H.cdf_eq_Gthr hS ⟨ht.1.le, ht.2⟩]
    unfold dV dP Gthr
    by_cases hs : t ∈ S
    · rw [if_pos ⟨ht, hs⟩, if_neg fun h => h.2 hs, max_eq_left (gv_of_mem hS ht hs)]; field_simp; ring
    · rw [if_neg fun h => hs h.2, if_pos ⟨ht, hs⟩, max_eq_right (gp_of_notMem hS ht hs)]; field_simp; ring

/-! ### The largest CDF -/

/-- Vickrey branch of the largest CDF. -/
noncomputable def _root_.RMUA.UV (n k : ℕ) (lam x c t : ℝ) : ℝ :=
  lam * HV n k (qs x c t) + Theta n k lam x / D n k (qs x c t)
/-- Pooling branch of the largest CDF. -/
noncomputable def _root_.RMUA.UP (n k : ℕ) (lam x c t : ℝ) : ℝ := lam * HP n k (qs x c t)
/-- The largest CDF in (B-10). -/
noncomputable def _root_.RMUA.Gup (n k : ℕ) (lam x c t : ℝ) : ℝ := min (UP n k lam x c t) (UV n k lam x c t)

theorem hasDerivAt_UV {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    HasDerivAt (UV n k lam x c) ((lam - h n k (qs x c t) * UV n k lam x c t) / (t - c)) t := by
  have hq := H.qmem ht
  have h0 := (H.tc_pos ht.1.le).ne'
  have hD := (D_pos (n := n) H.hk hq.1.le hq.2).ne'
  refine ((H.hasDerivAt_GV ht).add ((hasDerivAt_const t (Theta n k lam x)).div
    (H.hasDerivAt_Dq ⟨ht.1.le, ht.2.le⟩) hD)).congr_deriv ?_
  rw [q_mul_dD H.hk H.hkn, ← h_mul_D H.hk hq.1.le hq.2]
  unfold UV GV
  field_simp; ring

theorem hasDerivAt_UP {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    HasDerivAt (UP n k lam x c)
      ((lam - h n k (qs x c t) * UP n k lam x c t) / ((t - c) * gam n k (qs x c t))) t := by
  have hq := H.qmem ht
  have h0 := (H.tc_pos ht.1.le).ne'
  have hq0 := hq.1.ne'
  have hg := (gam_pos H.hk H.hkn hq.1.le hq.2).ne'
  refine (((hasDerivAt_HP H.hk H.hkn hq.1 hq.2).comp t (hasDerivAt_qs H.hx H.hc ht.1.le)).const_mul lam).congr_deriv ?_
  unfold UP; field_simp; ring

omit H in
/-- `N(q)=D(H_P-H_V)` is strictly decreasing. -/
theorem _root_.RMUA.N_strictAntiOn (hk : 1 ≤ k) (hkn : k < n) :
    StrictAntiOn (fun q => D n k q * (HP n k q - HV n k q)) (Set.Ioo 0 1) := by
  have hder : ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun q => D n k q * (HP n k q - HV n k q))
      (D n k q / q * ((1 / gam n k q - 1) * (h n k q * HP n k q - 1))) q := fun q hq => by
    have hD := (D_pos (n := n) hk hq.1.le hq.2).ne'
    have hg := (gam_pos hk hkn hq.1.le hq.2).ne'
    have hq0 := hq.1.ne'
    refine ((hasDerivAt_D hk q).mul ((hasDerivAt_HP hk hkn hq.1 hq.2).sub (hasDerivAt_HV hk hkn hq.1 hq.2))).congr_deriv ?_
    rw [dD_eq hk hkn hq.1 hq.2]; simp only [Pi.sub_apply]; field_simp; ring
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun q hq => (hder q hq).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioo] at hq
  rw [(hder q hq).deriv]
  have h1 := gam_pos hk hkn hq.1.le hq.2
  have h2 := gam_lt_one (n := n) hk hq.1.le hq.2
  have h3 := h_pos hk hkn hq.1 hq.2
  have h4 := HP_lt_inv_h hk hkn hq.1 hq.2
  rw [lt_div_iff₀ h3] at h4
  refine mul_neg_of_pos_of_neg (div_pos (D_pos hk hq.1.le hq.2) hq.1) (mul_neg_of_pos_of_neg ?_ (by linarith))
  rw [sub_pos, lt_div_iff₀ h1]; linarith

theorem UP_sub_UV {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    D n k (qs x c t) * (UP n k lam x c t - UV n k lam x c t) =
      lam * (D n k (qs x c t) * (HP n k (qs x c t) - HV n k (qs x c t))) - Theta n k lam x := by
  have hq := H.qmem ht
  have hD := (D_pos (n := n) H.hk hq.1.le hq.2).ne'
  unfold UP UV; field_simp; ring

/-- The two branches of the largest CDF cross at most once, from pooling to Vickrey. -/
theorem U_cmp_strictMonoOn :
    StrictMonoOn (fun t => D n k (qs x c t) * (UP n k lam x c t - UV n k lam x c t)) (Set.Ioo (erU x c) 1) := by
  intro s hs t ht hst
  have h1 := qs_strictAntiOn H.hx H.hc (Set.mem_Ici.2 hs.1.le) (Set.mem_Ici.2 ht.1.le) hst
  have h2 := N_strictAntiOn H.hk H.hkn (H.qmem ht) (H.qmem hs) h1
  beta_reduce at h2 ⊢
  rw [H.UP_sub_UV hs, H.UP_sub_UV ht]
  linarith [mul_lt_mul_of_pos_left h2 H.hlam]

/-- Thresholds above the switch use a reserve. -/
def _root_.RMUA.US (n k : ℕ) (lam x c : ℝ) : Set ℝ :=
  Set.Ioo (erU x c) 1 ∩ {t | 0 ≤ D n k (qs x c t) * (UP n k lam x c t - UV n k lam x c t)}

theorem measurableSet_US : MeasurableSet (US n k lam x c) :=
  Set.OrdConnected.measurableSet ⟨fun s hs t ht z hz => by
    have hz1 : z ∈ Set.Ioo (erU x c) 1 := ⟨hs.1.1.trans_le hz.1, hz.2.trans_lt ht.1.2⟩
    exact ⟨hz1, le_trans hs.2 (H.U_cmp_strictMonoOn.monotoneOn hs.1 hz1 hz.1)⟩⟩

theorem Gup_US {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    (t ∈ US n k lam x c → Gup n k lam x c t = UV n k lam x c t) ∧
    (t ∉ US n k lam x c → Gup n k lam x c t = UP n k lam x c t) := by
  have hq := H.qmem ht
  have hD := D_pos (n := n) H.hk hq.1.le hq.2
  constructor
  · intro h
    exact min_eq_right (sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hD).1 h.2))
  · intro h
    refine min_eq_left (le_of_lt ?_)
    by_contra h1
    exact h ⟨ht, mul_nonneg hD.le (sub_nonneg.2 (not_lt.1 h1))⟩

open Classical in
/-- Vickrey density of the largest lottery. -/
noncomputable def _root_.RMUA.uV (n k : ℕ) (lam x c t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (erU x c) 1 ∩ US n k lam x c then
    (lam - h n k (qs x c t) * UV n k lam x c t) / (t - c) else 0
open Classical in
/-- Pooling density of the largest lottery. -/
noncomputable def _root_.RMUA.uP (n k : ℕ) (lam x c t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (erU x c) 1 ∩ (US n k lam x c)ᶜ then
    (lam - h n k (qs x c t) * UP n k lam x c t) / ((t - c) * gam n k (qs x c t)) else 0

theorem Gup_pos {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : 0 < Gup n k lam x c t := by
  have hq := H.qmem ht
  have h1 := HV_pos (n := n) H.hk hq.1 hq.2
  have h2 := HV_lt_HP H.hk H.hkn hq.1 hq.2
  refine lt_min (mul_pos H.hlam (h1.trans h2)) ?_
  exact add_pos_of_pos_of_nonneg (mul_pos H.hlam h1) (div_nonneg H.hT (D_pos H.hk hq.1.le hq.2).le)

theorem h_mul_Gup_lt {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : h n k (qs x c t) * Gup n k lam x c t < lam := by
  have hq := H.qmem ht
  have h0 := h_pos H.hk H.hkn hq.1 hq.2
  have h1 := HP_lt_inv_h H.hk H.hkn hq.1 hq.2
  rw [lt_div_iff₀ h0] at h1
  have h2 : Gup n k lam x c t ≤ lam * HP n k (qs x c t) := min_le_left _ _
  nlinarith [mul_le_mul_of_nonneg_left h2 h0.le, mul_lt_mul_of_pos_left h1 H.hlam]

theorem uV_nonneg (t : ℝ) : 0 ≤ uV n k lam x c t := by
  unfold uV; split_ifs with h
  · rw [← (H.Gup_US h.1).1 h.2]
    exact div_nonneg (sub_pos.2 (H.h_mul_Gup_lt h.1)).le (H.tc_pos h.1.1.le).le
  · exact le_rfl

theorem uP_nonneg (t : ℝ) : 0 ≤ uP n k lam x c t := by
  unfold uP; split_ifs with h
  · rw [← (H.Gup_US h.1).2 h.2]
    have hq := H.qmem h.1
    exact div_nonneg (sub_pos.2 (H.h_mul_Gup_lt h.1)).le
      (mul_pos (H.tc_pos h.1.1.le) (gam_pos H.hk H.hkn hq.1.le hq.2)).le
  · exact le_rfl

theorem measurable_uV : Measurable (uV n k lam x c) := by
  classical
  refine measurable_piece (measurableSet_Ioo.inter H.measurableSet_US) (ContinuousOn.mono ?_ Set.inter_subset_left)
  exact (continuousOn_const.sub (H.continuousOn_h_qs.mul fun t ht =>
    (H.hasDerivAt_UV ht).continuousAt.continuousWithinAt)).div (by fun_prop) fun t ht => (H.tc_pos ht.1.le).ne'

theorem measurable_uP : Measurable (uP n k lam x c) := by
  classical
  refine measurable_piece (measurableSet_Ioo.inter H.measurableSet_US.compl)
    (ContinuousOn.mono ?_ Set.inter_subset_left)
  refine (continuousOn_const.sub (H.continuousOn_h_qs.mul fun t ht =>
    (H.hasDerivAt_UP ht).continuousAt.continuousWithinAt)).div
    ((by fun_prop : ContinuousOn (fun t => t - c) _).mul H.continuousOn_gam_qs)
    fun t ht => (mul_pos (H.tc_pos ht.1.le) (gam_pos H.hk H.hkn (H.qmem ht).1.le (H.qmem ht).2)).ne'

theorem u_bound (t : ℝ) : uV n k lam x c t ≤ lam * n / ((erU x c - c) * (n - k)) ∧
    uP n k lam x c t ≤ lam * n / ((erU x c - c) * (n - k)) := by
  have hnk : (0 : ℝ) < n - k := by have : (k : ℝ) < n := by exact_mod_cast H.hkn
                                   linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := H.hkn; omega : 0 < n)
  have hu0 : 0 < erU x c - c := H.tc_pos le_rfl
  have hB : 0 ≤ lam * n / ((erU x c - c) * (n - k)) :=
    div_nonneg (mul_nonneg H.hlam.le hn.le) (mul_pos hu0 hnk).le
  have hkey : ∀ t ∈ Set.Ioo (erU x c) 1, ∀ y, 0 ≤ y → ∀ g, ((n : ℝ) - k) / n ≤ g →
      (lam - h n k (qs x c t) * y) / ((t - c) * g) ≤ lam * n / ((erU x c - c) * (n - k)) := by
    intro t ht y hy g hg'
    have h0 := h_pos H.hk H.hkn (H.qmem ht).1 (H.qmem ht).2
    have htc := H.tc_pos ht.1.le
    have hg0 : 0 < g := (div_pos hnk hn).trans_le hg'
    rw [div_le_iff₀ hn] at hg'
    rw [div_le_div_iff₀ (mul_pos htc hg0) (mul_pos hu0 hnk)]
    have e1 : lam - h n k (qs x c t) * y ≤ lam := by linarith [mul_nonneg h0.le hy]
    have e2 : (erU x c - c) * (n - k) ≤ (t - c) * (g * n) :=
      mul_le_mul (by linarith [ht.1]) hg' hnk.le htc.le
    calc _ ≤ lam * ((erU x c - c) * (n - k)) := mul_le_mul_of_nonneg_right e1 (mul_pos hu0 hnk).le
      _ ≤ lam * ((t - c) * (g * n)) := mul_le_mul_of_nonneg_left e2 H.hlam.le
      _ = _ := by ring
  constructor
  · unfold uV; split_ifs with h
    · have h1 := (H.Gup_US h.1).1 h.2
      have := hkey t h.1 _ (H.Gup_pos h.1).le 1 (by
        rw [div_le_one hn]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith)
      rwa [mul_one, h1] at this
    · exact hB
  · unfold uP; split_ifs with h
    · have h1 := (H.Gup_US h.1).2 h.2
      have := hkey t h.1 _ (H.Gup_pos h.1).le _ (gam_ge H.hk H.hkn.le (H.qmem h.1).1.le (H.qmem h.1).2)
      rwa [h1] at this
    · exact hB

theorem u_int (p q : ℝ) : IntegrableOn (uV n k lam x c) (Set.Ioo p q) ∧ IntegrableOn (uP n k lam x c) (Set.Ioo p q) := by
  constructor
  · exact Integrable.of_bound (C := lam * n / ((erU x c - c) * (n - k))) H.measurable_uV.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (H.uV_nonneg t)]; exact (H.u_bound t).1)
  · exact Integrable.of_bound (C := lam * n / ((erU x c - c) * (n - k))) H.measurable_uP.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (H.uP_nonneg t)]; exact (H.u_bound t).2)

theorem u_ii {p q : ℝ} (hpq : p ≤ q) :
    IntervalIntegrable (fun t => uV n k lam x c t + uP n k lam x c t) volume p q := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpq]
  exact (H.u_int p q).1.add (H.u_int p q).2

theorem hasDerivAt_Gup {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) (hne : UP n k lam x c t ≠ UV n k lam x c t) :
    HasDerivAt (Gup n k lam x c) (uV n k lam x c t + uP n k lam x c t) t := by
  have cV := (H.hasDerivAt_UV ht).continuousAt
  have cP := (H.hasDerivAt_UP ht).continuousAt
  have hD := D_pos (n := n) H.hk (H.qmem ht).1.le (H.qmem ht).2
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have hs : t ∉ US n k lam x c := fun h => by
      have := sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hD).1 h.2); linarith
    have e : Gup n k lam x c =ᶠ[𝓝 t] UP n k lam x c := by
      filter_upwards [cP.eventually_lt cV h1] with z hz using min_eq_left hz.le
    refine ((H.hasDerivAt_UP ht).congr_of_eventuallyEq e).congr_deriv ?_
    unfold uV uP; rw [if_neg (fun h => hs h.2), if_pos ⟨ht, hs⟩, zero_add]
  · have hs : t ∈ US n k lam x c := ⟨ht, mul_nonneg hD.le (sub_pos.2 h1).le⟩
    have e : Gup n k lam x c =ᶠ[𝓝 t] UV n k lam x c := by
      filter_upwards [cV.eventually_lt cP h1] with z hz using min_eq_right hz.le
    refine ((H.hasDerivAt_UV ht).congr_of_eventuallyEq e).congr_deriv ?_
    unfold uV uP; rw [if_pos ⟨ht, hs⟩, if_neg (fun h => h.2 hs), add_zero]

theorem U_ties : {t ∈ Set.Ioo (erU x c) 1 | UP n k lam x c t = UV n k lam x c t}.Countable := by
  refine Set.Subsingleton.countable fun s hs t ht => H.U_cmp_strictMonoOn.injOn hs.1 ht.1 ?_
  beta_reduce; rw [hs.2, ht.2, sub_self, sub_self, mul_zero, mul_zero]

theorem Gup_u : Gup n k lam x c (erU x c) = 0 := by
  unfold Gup UP UV
  rw [qs_u H.hx H.hc]
  simp [HV, HP, I_one, L_one, J_one, D_one H.hkn]

theorem Gup_one : Gup n k lam x c 1 = 1 := by
  have hD := D_pos (n := n) H.hk H.hx.le H.hx1
  have hJ := J_pos H.hk H.hkn H.hx.le H.hx1
  unfold Gup UP UV
  rw [qs_one H.hc]
  have h1 : lam * HV n k x + Theta n k lam x / D n k x = 1 := by
    unfold HV Theta; field_simp; ring
  rw [h1, min_eq_right]
  have := H.hD
  rw [HP, ← mul_div_assoc, one_le_div hJ]
  unfold Delta at this; linarith

theorem continuousOn_Gup : ContinuousOn (Gup n k lam x c) (Set.Icc (erU x c) 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hh | hh
  · subst hh
    rw [ContinuousWithinAt, H.Gup_u]
    have h3 : Tendsto (qs x c) (𝓝[>] (erU x c)) (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := (hasDerivAt_qs H.hx H.hc (t := erU x c) le_rfl).continuousAt.tendsto
        rw [qs_u H.hx H.hc] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT H.u_lt_one] with t ht using (H.qmem ht).2
    have h4 : Tendsto (fun t => lam * HP n k (qs x c t)) (𝓝[>] (erU x c)) (𝓝 0) := by
      simpa using ((tendsto_HP_one H.hk H.hkn).comp h3).const_mul lam
    have h5 : Tendsto (Gup n k lam x c) (𝓝[>] (erU x c)) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT H.u_lt_one] with t ht using (H.Gup_pos ht).le
      · exact Eventually.of_forall fun t => min_le_left _ _
    have h6 : Set.Icc (erU x c) 1 ⊆ insert (erU x c) (Set.Ioi (erU x c)) := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h6)
    rw [nhdsWithin_insert, tendsto_sup]
    refine ⟨?_, h5⟩
    rw [← H.Gup_u]; exact tendsto_pure_nhds _ _
  · have hq := H.q_lt_one ⟨hh, ht.2⟩
    have hq0 := H.hx.trans_le hq.1
    have hqs := (hasDerivAt_qs H.hx H.hc ht.1).continuousAt
    have h1 : ContinuousAt (UP n k lam x c) t :=
      (ContinuousAt.comp (f := qs x c) (g := HP n k) (hasDerivAt_HP H.hk H.hkn hq0 hq.2).continuousAt hqs).const_mul lam
    have h2 : ContinuousAt (UV n k lam x c) t :=
      ((ContinuousAt.comp (f := qs x c) (g := HV n k)
        (hasDerivAt_HV H.hk H.hkn hq0 hq.2).continuousAt hqs).const_mul lam).add
      (continuousAt_const.div (ContinuousAt.comp (f := qs x c) (g := D n k)
        continuous_D.continuousAt hqs) (D_pos H.hk hq0.le hq.2).ne')
    have h3 : ContinuousAt (Gup n k lam x c) t := Tendsto.min h1 h2
    exact h3.continuousWithinAt

theorem u_integral {t : ℝ} (ht : t ∈ Set.Icc (erU x c) 1) :
    ∫ s in (erU x c)..t, (uV n k lam x c s + uP n k lam x c s) = Gup n k lam x c t := by
  have := integral_eq_of_hasDerivAt_off_countable_of_le (Gup n k lam x c) _ ht.1 H.U_ties
    (H.continuousOn_Gup.mono (Set.Icc_subset_Icc_right ht.2)) (fun s hs => ?_) (H.u_ii ht.1)
  · rw [this, H.Gup_u, sub_zero]
  · have hs1 : s ∈ Set.Ioo (erU x c) 1 := ⟨hs.1.1, hs.1.2.trans_le ht.2⟩
    exact H.hasDerivAt_Gup hs1 fun h => hs.2 ⟨hs1, h⟩

theorem u_low : ∫ s in a..(erU x c), (uV n k lam x c s + uP n k lam x c s) = 0 := by
  rw [intervalIntegral.integral_of_le H.ha]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : t ∉ Set.Ioo (erU x c) 1 := fun h => not_lt.2 ht.2 h.1
  unfold uV uP; rw [if_neg (fun h => this h.1), if_neg (fun h => this h.1), add_zero]

/-- The optimal lottery with the largest CDF. -/
theorem exists_upper : ∃ (ℓ : Lottery a 1) (gV gP : ℝ → ℝ), Control n k lam x c ℓ gV gP ∧
    (∀ t ∈ Set.Ico (erU x c) 1, ℓ.cdf t = Gup n k lam x c t) ∧
    gV = uV n k lam x c ∧ gP = uP n k lam x c := by
  have htot : (0 : ℝ) + ∫ s in a..1, (uV n k lam x c s + uP n k lam x c s) = 1 := by
    rw [zero_add, ← intervalIntegral.integral_add_adjacent_intervals (H.u_ii H.ha) (H.u_ii H.u_lt_one.le),
      H.u_low, H.u_integral ⟨H.u_lt_one.le, le_rfl⟩, H.Gup_one, zero_add]
  let ℓ : Lottery a 1 := Lottery.ofDensities (H.ha.trans H.u_lt_one.le) 0 (uV n k lam x c) (uP n k lam x c) le_rfl
    H.measurable_uV H.measurable_uP H.uV_nonneg H.uP_nonneg (H.u_int a 1).1 (H.u_int a 1).2 htot
  have hh : ℓ.HasDensities 0 (uV n k lam x c) (uP n k lam x c) := Lottery.ofDensities_has _ _ _ _ _ _ _ _ _ _ _ _
  have hcdf : ∀ t ∈ Set.Ico (erU x c) 1, ℓ.cdf t = Gup n k lam x c t := fun t ht => by
    rw [hh.cdf_eq ⟨H.ha.trans ht.1, ht.2⟩, ← intervalIntegral.integral_add_adjacent_intervals
      (H.u_ii H.ha) (H.u_ii ht.1), H.u_low, H.u_integral ⟨ht.1, ht.2.le⟩, zero_add, zero_add]
  refine ⟨ℓ, _, _, ⟨hh, fun t ht => ?_, ?_⟩, hcdf, rfl, rfl⟩
  · unfold uV uP; rw [if_neg fun h => ht h.1, if_neg fun h => ht h.1]; exact ⟨rfl, rfl⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hq := H.qmem ht
    have h0 := (H.tc_pos ht.1.le).ne'
    have hg := (gam_pos H.hk H.hkn hq.1.le hq.2).ne'
    rw [hcdf t ⟨ht.1.le, ht.2⟩]
    unfold uV uP
    by_cases hs : t ∈ US n k lam x c
    · rw [if_pos ⟨ht, hs⟩, if_neg fun h => h.2 hs, (H.Gup_US ht).1 hs]; field_simp; ring
    · rw [if_neg fun h => hs h.2, if_pos ⟨ht, hs⟩, (H.Gup_US ht).2 hs]; field_simp; ring

end ThrHyp

/-! ### Mixtures -/

/-- The lottery that runs `ℓ` with probability `θ` and `ℓ'` otherwise. -/
noncomputable def Lottery.mix (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ℓ ℓ' : Lottery a 1) : Lottery a 1 where
  KV := ENNReal.ofReal θ • ℓ.KV + ENNReal.ofReal (1 - θ) • ℓ'.KV
  KP := ENNReal.ofReal θ • ℓ.KP + ENNReal.ofReal (1 - θ) • ℓ'.KP
  prob := ⟨by
    have h1 : (ℓ.KV + ℓ.KP) Set.univ = 1 := measure_univ
    have h2 : (ℓ'.KV + ℓ'.KP) Set.univ = 1 := measure_univ
    rw [Measure.add_apply] at h1 h2
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [add_add_add_comm, ← mul_add, ← mul_add, h1, h2, mul_one, mul_one,
      ← ENNReal.ofReal_add hθ.1 (sub_nonneg.2 hθ.2)]; simp⟩
  supp := by
    have h1 := ℓ.supp
    have h2 := ℓ'.supp
    rw [Measure.add_apply, add_eq_zero] at h1 h2
    simp [Measure.add_apply, Measure.smul_apply, h1.1, h1.2, h2.1, h2.2]

theorem integrable_RV' (ℓ : Lottery a 1) {F : Measure ℝ} [IsProbabilityMeasure F] :
    Integrable (RV n k 1 F) ℓ.KV ∧ Integrable (RP n k a 1 F) ℓ.KP := by
  constructor
  · have h1 := (integrable_wtail_comp ℓ.suppV F (continuous_A (n := n) (k := k)) 0).add
      (integrable_tail_integral (n := n) (k := k) ℓ.suppV F)
    refine h1.congr (Eventually.of_forall fun s => ?_)
    simp [RV]
  · have h1 := ((integrable_const (k * a : ℝ)).add (integrable_wtail_comp ℓ.suppP F
      (continuous_AP (n := n) (k := k)) a)).add (integrable_tail_integral (n := n) (k := k) ℓ.suppP F)
    refine h1.congr (Eventually.of_forall fun s => ?_)
    simp [RP]

theorem lotLoss_mix (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ℓ ℓ' : Lottery a 1) {F : Measure ℝ}
    [IsProbabilityMeasure F] : lotLoss n k a 1 lam (Lottery.mix θ hθ ℓ ℓ') F =
      θ * lotLoss n k a 1 lam ℓ F + (1 - θ) * lotLoss n k a 1 lam ℓ' F := by
  obtain ⟨a1, a2⟩ := integrable_RV' (n := n) (k := k) ℓ (F := F)
  obtain ⟨b1, b2⟩ := integrable_RV' (n := n) (k := k) ℓ' (F := F)
  unfold lotLoss Lottery.mix
  simp only
  rw [integral_add_measure (a1.smul_measure ENNReal.ofReal_ne_top) (b1.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (a2.smul_measure ENNReal.ofReal_ne_top) (b2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hθ.1, ENNReal.toReal_ofReal (sub_nonneg.2 hθ.2)]
  simp only [smul_eq_mul]; ring

/-! ### The proposition -/

/-- The lottery `ℓ` is optimal for the unrestricted problem. -/
def OptLottery (lam : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hkn : k ≤ n) (ℓ : Lottery a 1) : Prop :=
  IsOptimal lam (Set.univ : Set (Mechanism n k a 1)) (lotteryAuction ha0 ha1 hkn ℓ).toMechanism

theorem optLottery_iff_loss (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ℓ : Lottery a 1) : OptLottery lam ha0 ha1.le hkn.le ℓ ↔
      ∀ F ∈ Laws a 1, lotLoss n k a 1 lam ℓ F ≤ psi n k lam (xOpt n k lam a) (cOpt n k lam a) := by
  obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam ha1
  have h1 := theorem1 hk hkn hlam ha0 ha1 hS
  have hv : value lam (Set.univ : Set (Mechanism n k a 1)) =
      ((psi n k lam (xOpt n k lam a) (cOpt n k lam a) : ℝ) : EReal) := h1.2.2.2.2.2.1
  constructor
  · intro h F hF
    have h2 : loss lam (lotteryAuction ha0 ha1.le hkn.le ℓ).toMechanism F ≤ _ :=
      (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam (lotteryAuction ha0 ha1.le hkn.le ℓ).toMechanism F) F hF).trans
        (h.2.trans hv).le
    rwa [loss_lottery ha0 ha1.le hkn.le ℓ lam hF, EReal.coe_le_coe_iff] at h2
  · intro h
    refine ⟨Set.mem_univ _, le_antisymm ?_ (iInf₂_le (f := fun M _ => worstLoss lam M) _ (Set.mem_univ _))⟩
    rw [hv]
    refine iSup₂_le fun F hF => ?_
    rw [loss_lottery ha0 ha1.le hkn.le ℓ lam hF, EReal.coe_le_coe_iff]
    exact h F hF

/-- **Proposition B-1 (optimal lotteries).** With `x,c,u` from Theorem 1:
1. a lottery over the two formats is optimal among all mechanisms iff its two measures have densities
   supported on `[u,1]` that satisfy the control equation (B-9);
2. every optimal lottery has `F⋆` as its unique worst law;
3. in each outer regime the optimal lottery is unique;
4. two optimal lotteries attain the bounds (B-10) simultaneously at every threshold, and every optimal
   CDF lies between them; in the middle regime the two CDFs differ near `a=u`;
5. mixtures of optimal lotteries are optimal. -/
theorem propositionB1 (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let x := xOpt n k lam a
    let c := cOpt n k lam a
    let u := uOpt n k lam a
    let Opt := OptLottery (n := n) (k := k) (a := a) lam ha0 ha1.le hkn.le
    (∀ ℓ, Opt ℓ ↔ ∃ gV gP : ℝ → ℝ, ℓ.HasDensities 0 gV gP ∧ (∀ t ∉ Set.Ioo u 1, gV t = 0 ∧ gP t = 0) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo u 1)),
        (t - c) * (gV t + gam n k (qs x c t) * gP t) + h n k (qs x c t) * ℓ.cdf t = lam) ∧
    (∀ ℓ, Opt ℓ → ∀ F ∈ Laws a 1, loss lam (lotteryAuction ha0 ha1.le hkn.le ℓ).toMechanism F =
      value lam (Set.univ : Set (Mechanism n k a 1)) → F = Fstar n k lam a) ∧
    (a ≤ aLow n k lam ∨ aHigh n k lam ≤ a → ∀ ℓ ℓ', Opt ℓ → Opt ℓ' → ℓ.KV = ℓ'.KV ∧ ℓ.KP = ℓ'.KP) ∧
    (∃ lo hi, Opt lo ∧ Opt hi ∧
      (∀ t ∈ Set.Ioo u 1,
        lo.cdf t = max (lam * HV n k (qs x c t)) (lam * HP n k (qs x c t) - Delta n k lam x / J n k (qs x c t)) ∧
        hi.cdf t = min (lam * HP n k (qs x c t)) (lam * HV n k (qs x c t) + Theta n k lam x / D n k (qs x c t))) ∧
      (∀ ℓ, Opt ℓ → ∀ t ∈ Set.Ioo u 1, lo.cdf t ≤ ℓ.cdf t ∧ ℓ.cdf t ≤ hi.cdf t) ∧
      (aLow n k lam < a → a < aHigh n k lam → ∀ᶠ t in 𝓝[>] u, lo.cdf t < hi.cdf t)) ∧
    (∀ θ hθ ℓ ℓ', Opt ℓ → Opt ℓ' → Opt (Lottery.mix θ hθ ℓ ℓ')) := by
  intro x c u Opt
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hu : erU x c = u := erU_table hk hkn hlam
  have hsl := slacks (a := a) hk hkn hlam ha1
  have hiff := optLottery_iff_loss (n := n) (k := k) (a := a) hk hkn hlam ha0 ha1
  have hC : ∀ ℓ, Opt ℓ → ∃ gV gP, Control n k lam x c ℓ gV gP := fun ℓ h =>
    H.control_of_optimal ha0 (cOpt_nonneg hk hkn hlam) ℓ ((hiff ℓ).1 h)
  have hC' : ∀ ℓ gV gP, Control n k lam x c ℓ gV gP → Opt ℓ := fun ℓ gV gP h =>
    (hiff ℓ).2 fun F hF => (H.control_worst h hF).1
  obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam ha1
  have hv : value lam (Set.univ : Set (Mechanism n k a 1)) = ((psi n k lam x c : ℝ) : EReal) :=
    (theorem1 hk hkn hlam ha0 ha1 hS).2.2.2.2.2.1
  refine ⟨fun ℓ => ⟨fun h => ?_, fun h => ?_⟩, fun ℓ h F hF hl => ?_, fun ho ℓ ℓ' h h' => ?_, ?_, fun θ hθ ℓ ℓ' h h' => ?_⟩
  · obtain ⟨gV, gP, Co⟩ := hC ℓ h
    rw [← hu]; exact ⟨gV, gP, Co.has, Co.low, Co.ctl⟩
  · obtain ⟨gV, gP, h1, h2, h3⟩ := h
    rw [← hu] at h2 h3
    exact hC' ℓ gV gP ⟨h1, h2, h3⟩
  · obtain ⟨gV, gP, Co⟩ := hC ℓ h
    rw [loss_lottery ha0 ha1.le hkn.le ℓ lam hF, hv, EReal.coe_eq_coe_iff] at hl
    exact (H.control_worst Co hF).2 hl
  · obtain ⟨gV, gP, Co⟩ := hC ℓ h
    obtain ⟨gV', gP', Co'⟩ := hC ℓ' h'
    exact H.control_unique Co Co' (ho.imp hsl.2.2.1.2 hsl.2.2.2.2)
  · obtain ⟨hi, gV, gP, Co, hcdf, -, -⟩ := H.exists_upper
    rw [← hu]
    have e1 : ∀ t ∈ Set.Ioo (erU x c) 1, (thrLottery H hS).cdf t = Gthr n k lam x c t :=
      fun t ht => H.cdf_eq_Gthr hS ⟨ht.1.le, ht.2⟩
    have e2 : ∀ t ∈ Set.Ioo (erU x c) 1, hi.cdf t = Gup n k lam x c t := fun t ht => hcdf t ⟨ht.1.le, ht.2⟩
    refine ⟨thrLottery H hS, hi, hC' _ _ _ (H.control_thr hS), hC' _ _ _ Co, fun t ht => ⟨e1 t ht, e2 t ht⟩,
      fun ℓ h t ht => ?_, fun h1 h2 => ?_⟩
    · obtain ⟨gV', gP', Co'⟩ := hC ℓ h
      obtain ⟨a1, a2, a3, a4⟩ := H.cdf_bounds Co' ht
      rw [e1 t ht, e2 t ht]
      exact ⟨max_le a1 a2, le_min a3 a4⟩
    · have hT : 0 < Theta n k lam x := lt_of_le_of_ne hsl.1 fun h => absurd (hsl.2.2.1.1 h.symm) (not_le.2 h1)
      have hD : 0 < Delta n k lam x := lt_of_le_of_ne hsl.2.1 fun h => absurd (hsl.2.2.2.1 h.symm) (not_le.2 h2)
      have h3 : Tendsto (qs x c) (𝓝[>] (erU x c)) (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have := (hasDerivAt_qs H.hx H.hc (t := erU x c) le_rfl).continuousAt.tendsto
          rw [qs_u H.hx H.hc] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT H.u_lt_one] with t ht using (H.qmem ht).2
      have h4 : Tendsto (fun t => lam * HP n k (qs x c t)) (𝓝[>] (erU x c)) (𝓝 0) := by
        simpa using ((tendsto_HP_one hk hkn).comp h3).const_mul lam
      filter_upwards [h4.eventually (gt_mem_nhds hD), Ioo_mem_nhdsGT H.u_lt_one] with t h5 ht
      rw [e1 t ht, e2 t ht]
      have hq : qs x c t ∈ Set.Ioo 0 1 := H.qmem ht
      have h6 := mul_lt_mul_of_pos_left (HV_lt_HP hk hkn hq.1 hq.2) hlam
      have h7 := div_pos hT (D_pos (n := n) hk hq.1.le hq.2)
      have hJ := J_pos hk hkn hq.1.le hq.2
      have hJ1 : J n k (qs x c t) ≤ 1 := by
        have a1 := L_pos (n := n) hk hq.1.le hq.2
        have a2 := D_le_one (n := n) (k := k) hq.1.le hq.2.le
        have a3 := D_nonneg (n := n) (k := k) hq.1.le hq.2.le
        unfold J; nlinarith [hq.1, hq.2]
      have h8 : Delta n k lam x ≤ Delta n k lam x / J n k (qs x c t) := by
        rw [le_div_iff₀ hJ]; exact mul_le_of_le_one_right hD.le hJ1
      have h9 : GP n k lam x c t < GV n k lam x c t := by
        have := H.GV_pos ht
        unfold GP; linarith
      unfold Gthr
      rw [max_eq_left h9.le]
      refine lt_min h6 ?_
      change lam * HV n k (qs x c t) < lam * HV n k (qs x c t) + Theta n k lam x / D n k (qs x c t)
      linarith
  · refine (hiff _).2 fun F hF => ?_
    haveI := hF.prob
    rw [lotLoss_mix]
    have h1 := mul_le_mul_of_nonneg_left ((hiff ℓ).1 h F hF) hθ.1
    have h2 := mul_le_mul_of_nonneg_left ((hiff ℓ').1 h' F hF) (sub_nonneg.2 hθ.2)
    linarith

end RMUA
