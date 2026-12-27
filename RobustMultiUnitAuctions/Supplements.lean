import RobustMultiUnitAuctions.Remarks
import RobustMultiUnitAuctions.Proposition6

/-!
# Further claims made in the text

* From an earlier version of the paper: for `k=n` the optimal random price is unique and fixed prices are strictly
  suboptimal.
* Section 3.3 and Appendix B.3: an optimal lottery may also use the two formats in the reverse order.
* Section 4.1: the revenue bound is sharp against every law of nature's family.
* Section 2: expected revenue is well defined for every mechanism.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b x c lam : ℝ}

/-! ### Uniqueness of the optimal random price for `k=n` -/

section price
variable (hn : 1 ≤ n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
include hn hlam ha0 ha1

theorem mean_erLaw (hx : 0 < x) (hx1 : x ≤ 1) : ∫ t, t ∂(erLaw x 0) = x * (1 - Real.log x) := by
  have eu : erU x 0 = x := by unfold erU; ring
  rw [integral_erLaw_of_bdd hx one_pos measurable_id' (B := 1) (fun t ht => by
    rw [eu] at ht; rw [abs_of_nonneg (hx.le.trans ht.1)]; exact ht.2) (by rw [eu]; exact hx1), eu,
    intervalIntegral.integral_congr (g := fun t => x * t⁻¹) (fun t ht => by
      rw [Set.uIcc_of_le hx1] at ht
      have := (hx.trans_le ht.1).ne'
      dsimp only; rw [sub_zero, sub_zero]; field_simp),
    intervalIntegral.integral_const_mul, integral_inv_of_pos hx one_pos, Real.log_div one_ne_zero hx.ne',
    Real.log_one]
  ring

/-- The two facts that pin down an optimal price law: it never charges less than `x`, and a buyer of value
`u ≥ x` pays `λu` minus the per-buyer value. -/
theorem price_facts (ℓ : Lottery a 1) (hKP : ℓ.KP = 0)
    (hopt : ∀ F ∈ Laws a 1, lotLoss n n a 1 lam ℓ F ≤ Vfull n lam a) :
    (∀ᵐ s ∂ℓ.KV, s ∈ Set.Icc (xFull lam a) 1) ∧
    ∀ u ∈ Set.Icc (xFull lam a) 1, ∫ s, (if s ≤ u then s else 0) ∂ℓ.KV =
      lam * u - xFull lam a * (lam - 1 - lam * Real.log (xFull lam a)) := by
  obtain ⟨hx, hx1, hdx, hK⟩ := xFull_mem hlam ha1
  set x := xFull lam a with hxdef
  set v := x * (lam - 1 - lam * Real.log x) with hv
  haveI := reserve_prob ℓ hKP
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsup : ∀ᵐ s ∂ℓ.KV, s ∈ Set.Icc a 1 := ℓ.suppV
  have eu : erU x 0 = x := by unfold erU; ring
  have hlaw : IsLaw a 1 (erLaw x 0) := isLaw_erLaw hx hx1.le one_pos (by rw [eu]; exact hdx)
  haveI := hlaw.prob
  have hloss : ∀ F ∈ Laws a 1, lam * Bench n n F - n * ∫ s, s * wtail F s ∂ℓ.KV ≤ n * v := fun F hF => by
    have h1 := hopt F hF
    rw [lotLoss_reserve ℓ hKP] at h1
    simp_rw [RV_full hn] at h1
    rw [integral_const_mul] at h1
    refine h1.trans (le_of_eq ?_)
    unfold Vfull; rw [← hxdef, hv]; ring
  -- prices are at least `x`
  have hw : ∀ s ∈ Set.Icc a 1, s * wtail (erLaw x 0) s = min s x := fun s hs => by
    rcases le_total s x with h | h
    · rw [wtail_eq_one_of_le (isLaw_erLaw hx hx1.le one_pos eu.ge) h, mul_one, min_eq_left h]
    · rw [wtail_erLaw hx hx1.le one_pos ⟨by rw [eu]; exact h, hs.2⟩, min_eq_right h, qs]
      have := (hx.trans_le h).ne'
      rw [sub_zero, sub_zero]; field_simp
  have hmin_int : Integrable (fun s => min s x) ℓ.KV :=
    Integrable.of_bound (by fun_prop) 1 (hsup.mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (ha0.trans hs.1) hx.le)]; exact (min_le_left _ _).trans hs.2)
  have h1 : ∫ s, min s x ∂ℓ.KV = x := by
    refine le_antisymm ?_ ?_
    · calc _ ≤ ∫ _s, x ∂ℓ.KV := integral_mono hmin_int (integrable_const _) fun s => min_le_right _ _
        _ = x := by simp
    · have := hloss _ hlaw
      rw [erLaw_mean_full hn hx hx1.le hdx, integral_congr_ae (hsup.mono hw)] at this
      have h2 : n * (lam * (x * (1 - Real.log x)) - ∫ s, min s x ∂ℓ.KV) ≤ n * v := by linarith
      have h3 := le_of_mul_le_mul_left h2 hn0
      rw [hv] at h3; linarith
  have hge : ∀ᵐ s ∂ℓ.KV, s ∈ Set.Icc x 1 := by
    have h2 := (integral_eq_iff_of_ae_le (μ := ℓ.KV) (f := fun s => min s x) (g := fun _ => x) hmin_int
      (integrable_const _) (Eventually.of_forall fun s => min_le_right _ _)).1 (by rw [h1]; simp)
    filter_upwards [h2, hsup] with s hs hs'
    exact ⟨min_eq_right_iff.1 hs, hs'.2⟩
  refine ⟨hge, ?_⟩
  set m : ℝ → ℝ := fun u => ∫ s, (if s ≤ u then s else 0) ∂ℓ.KV with hm
  have hgm : Measurable fun z : ℝ × ℝ => if z.2 ≤ z.1 then z.2 else 0 :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_snd measurable_const
  have hid : Integrable (fun s : ℝ => s) ℓ.KV := Integrable.of_bound measurable_id'.aestronglyMeasurable 1
    (hsup.mono fun s hs => by rw [Real.norm_eq_abs, abs_of_nonneg (ha0.trans hs.1)]; exact hs.2)
  have hgi : ∀ u, Integrable (fun s => if s ≤ u then s else 0) ℓ.KV := fun u =>
    hid.mono (hgm.comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun s => by
      split_ifs <;> simp)
  have hmono : Monotone m := fun u w huw => by
    refine integral_mono_ae (hgi u) (hgi w) (hsup.mono fun s hs => ?_)
    have h0 : 0 ≤ s := ha0.trans hs.1
    dsimp only
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (h2.trans huw) h3
    · exact h0
    · exact le_rfl
  -- point masses
  have hdir : ∀ u ∈ Set.Icc x 1, lam * u - v ≤ m u := fun u hu => by
    have hu' : u ∈ Set.Icc a 1 := ⟨hdx.trans hu.1, hu.2⟩
    have h2 := hloss _ (isLaw_dirac hu')
    rw [Bench_dirac_full hn hu', integral_congr_ae (g := fun s => if s ≤ u then s else 0)
      (Eventually.of_forall fun s => by dsimp only; rw [wtail_dirac]; split_ifs <;> simp)] at h2
    have h3 : n * (lam * u - m u) ≤ n * v := by simp only [hm]; linarith
    linarith [le_of_mul_le_mul_left h3 hn0]
  -- the average over the equal-revenue law
  have hFs : ∀ᵐ u ∂(erLaw x 0), u ∈ Set.Icc x 1 := (isLaw_erLaw hx hx1.le one_pos eu.ge).ae_mem
  have hprod : Integrable (Function.uncurry fun u s : ℝ => if s ≤ u then s else 0) ((erLaw x 0).prod ℓ.KV) :=
    (hid.comp_snd (erLaw x 0)).mono hgm.aestronglyMeasurable (Eventually.of_forall fun z => by
      simp only [Function.uncurry]; split_ifs <;> simp)
  have havg : ∫ u, m u ∂(erLaw x 0) = x := by
    simp only [hm]
    rw [integral_integral_swap hprod]
    have h2 : ∀ s, ∫ u, (if s ≤ u then s else 0) ∂(erLaw x 0) = s * wtail (erLaw x 0) s := fun s => by
      have : (fun u => if s ≤ u then s else 0) = (Set.Ici s).indicator fun _ => s := by
        ext u; simp [Set.indicator]
      rw [this, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]; rfl
    simp_rw [h2]
    rw [integral_congr_ae (hsup.mono hw), h1]
  have hmi : Integrable m (erLaw x 0) := hprod.integral_prod_left
  have hidF : Integrable (fun u : ℝ => u) (erLaw x 0) := Integrable.of_bound measurable_id'.aestronglyMeasurable 1
    (hFs.mono fun u hu => by rw [Real.norm_eq_abs, abs_of_nonneg (hx.le.trans hu.1)]; exact hu.2)
  have hzero : ∀ᵐ u ∂(erLaw x 0), lam * u - v = m u := by
    have hf : Integrable (fun u => lam * u - v) (erLaw x 0) := (hidF.const_mul lam).sub (integrable_const _)
    refine (integral_eq_iff_of_ae_le hf hmi (hFs.mono hdir)).1 ?_
    rw [havg, integral_sub (hidF.const_mul lam) (integrable_const _), integral_const_mul,
      mean_erLaw hn hlam ha0 ha1 hx hx1.le, hv]
    simp; ring
  intro u hu
  refine le_antisymm ?_ (hdir u hu)
  rcases hu.2.eq_or_lt with h | h
  · rw [h]
    exact (ae_atom hzero (by rw [erLaw_atom hx hx1.le one_pos]; exact hx)).ge
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hu0 : 0 < u := hx.trans_le hu.1
    set w := min 1 (u + ε / lam) with hw'
    have huw : u < w := lt_min h (by linarith [div_pos hε hlam])
    have hw1 : w ≤ 1 := min_le_left _ _
    have hpos : (erLaw x 0) (Set.Ioo u w) ≠ 0 := by
      intro h0
      have e1 : tail (erLaw x 0) u ≤ wtail (erLaw x 0) w := by
        have : Set.Ioi u ⊆ Set.Ioo u w ∪ Set.Ici w := fun t ht => by
          rcases lt_or_ge t w with h5 | h5
          · exact Or.inl ⟨ht, h5⟩
          · exact Or.inr h5
        refine (measureReal_mono this).trans ((measureReal_union_le _ _).trans ?_)
        rw [measureReal_def (s := Set.Ioo u w), h0]; simp [wtail]
      rw [tail_erLaw_high hx hx1.le one_pos (by rw [eu]; exact hu.1) h,
        wtail_erLaw hx hx1.le one_pos ⟨by rw [eu]; exact hu.1.trans huw.le, hw1⟩, qs] at e1
      have : (1 - 0) * x / (w - 0) < (1 - 0) * x / (u - 0) :=
        div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
      linarith
    obtain ⟨t, ht, ht'⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually hzero).exists
    have h5 : m u ≤ m t := hmono ht.1.le
    have h6 : t ≤ u + ε / lam := ht.2.le.trans (min_le_right _ _)
    have h7 : lam * t ≤ lam * u + ε := by
      calc lam * t ≤ lam * (u + ε / lam) := mul_le_mul_of_nonneg_left h6 hlam.le
        _ = _ := by field_simp
    change m u ≤ _
    linarith

/-- **From an earlier version of the paper.** For `k=n` the random price of Section 3.2 is the only optimal one, whether optimality is
understood among common random prices or among all mechanisms. -/
theorem price_unique (ℓ : Lottery a 1) (hKP : ℓ.KP = 0)
    (hopt : IsOptimal lam (randReserve n n a 1) (lotteryAuction (n := n) ha0 ha1.le le_rfl ℓ).toMechanism ∨
      IsOptimal lam univ (lotteryAuction (n := n) ha0 ha1.le le_rfl ℓ).toMechanism) :
    ℓ.KV = priceLaw lam (xFull lam a) := by
  obtain ⟨hx, hx1, hdx, hK⟩ := xFull_mem hlam ha1
  obtain ⟨-, -, f1, -, -, -, -, v1, -, v2, -⟩ := full_supply hn hlam ha0 ha1
  have h1 : ∀ F ∈ Laws a 1, lotLoss n n a 1 lam ℓ F ≤ Vfull n lam a := fun F hF => by
    rw [← EReal.coe_le_coe_iff, ← loss_lottery ha0 ha1.le le_rfl ℓ lam hF]
    refine (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam _ F) F hF).trans ?_
    rcases hopt with h | h
    · exact h.2.le.trans v2.le
    · exact h.2.le.trans v1.le
  have h2 : ∀ F ∈ Laws a 1, lotLoss n n a 1 lam (priceLottery hx hx1 hlam hK hdx) F ≤ Vfull n lam a := fun F hF => by
    rw [← EReal.coe_le_coe_iff, ← loss_lottery ha0 ha1.le le_rfl _ lam hF]; exact f1 F hF
  obtain ⟨a1, a2⟩ := price_facts hn hlam ha0 ha1 ℓ hKP h1
  obtain ⟨b1, b2⟩ := price_facts hn hlam ha0 ha1 (priceLottery hx hx1 hlam hK hdx) rfl h2
  change ℓ.KV = (priceLottery hx hx1 hlam hK hdx).KV
  set ℓ' := priceLottery hx hx1 hlam hK hdx
  have key : ∀ (l : Lottery a 1), (∀ᵐ s ∂l.KV, s ∈ Set.Icc (xFull lam a) 1) → ∀ u,
      l.KV.withDensity (fun s => ENNReal.ofReal s) (Set.Iic u) =
        if u < xFull lam a then 0 else ENNReal.ofReal (∫ s, (if s ≤ min u 1 then s else 0) ∂l.KV) := fun l hl u => by
    rw [withDensity_apply _ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
    split_ifs with h
    · rw [lintegral_eq_zero_iff (ENNReal.measurable_ofReal.indicator measurableSet_Iic)]
      filter_upwards [hl] with s hs
      rw [Set.indicator_of_notMem (by simpa using h.trans_le hs.1)]; rfl
    · rw [ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr_ae (hl.mono fun s hs => ?_)
        have : s ≤ min u 1 ↔ s ≤ u := ⟨fun h => h.trans (min_le_left _ _), fun h => le_min h hs.2⟩
        simp only [Set.indicator, Set.mem_Iic, this]
        split_ifs <;> simp
      · refine Integrable.of_bound (Measurable.ite measurableSet_Iic measurable_id measurable_const).aestronglyMeasurable 1
          (hl.mono fun s hs => ?_)
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (hx.le.trans hs.1)]; exact hs.2
        · simp
      · filter_upwards [hl] with s hs
        split_ifs
        · exact hx.le.trans hs.1
        · exact le_rfl
  have hfin : ∀ (l : Lottery a 1), (∀ᵐ s ∂l.KV, s ∈ Set.Icc (xFull lam a) 1) →
      IsFiniteMeasure (l.KV.withDensity fun s => ENNReal.ofReal s) := fun l hl => by
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    calc _ ≤ ∫⁻ _s, 1 ∂l.KV := lintegral_mono_ae (hl.mono fun s hs => by simpa using hs.2)
      _ < ⊤ := by simp
  haveI := hfin ℓ a1
  haveI := hfin ℓ' b1
  have hν : ℓ.KV.withDensity (fun s => ENNReal.ofReal s) = ℓ'.KV.withDensity fun s => ENNReal.ofReal s := by
    refine Measure.ext_of_Iic _ _ fun u => ?_
    rw [key ℓ a1, key ℓ' b1]
    split_ifs with h
    · rfl
    · have hu : min u 1 ∈ Set.Icc (xFull lam a) 1 := ⟨le_min (not_lt.1 h) hx1.le, min_le_right _ _⟩
      rw [a2 _ hu, b2 _ hu]
  have hinv : ∀ (l : Lottery a 1), (∀ᵐ s ∂l.KV, s ∈ Set.Icc (xFull lam a) 1) →
      (l.KV.withDensity fun s => ENNReal.ofReal s).withDensity (fun s => ENNReal.ofReal s)⁻¹ = l.KV := fun l hl =>
    withDensity_inv_same ENNReal.measurable_ofReal
      (hl.mono fun s hs => (ENNReal.ofReal_pos.2 (hx.trans_le hs.1)).ne') (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  rw [← hinv ℓ a1, hν, hinv ℓ' b1]

/-- For `k=n` and `a<1` every deterministic price is strictly suboptimal. -/
theorem price_det_strict : value lam (randReserve n n a 1) < value lam (detReserve n n a 1) := by
  obtain ⟨hx, hx1, hdx, hK⟩ := xFull_mem hlam ha1
  refine lt_of_le_of_ne (value_mono fun _ hM => detReserve_subset hM) fun he => ?_
  have ht : max a (lam / (1 + lam)) ∈ Set.Icc a 1 :=
    ⟨le_max_left _ _, max_le ha1.le ((div_le_one (by linarith)).2 (by linarith))⟩
  have ho := (((det_full hn hlam ha0 ha1).2 _ ht).1).2 rfl
  have h1 := price_unique hn hlam ha0 ha1 (fixedLottery _ ht) rfl (Or.inl
    ⟨detReserve_subset ho.1, ho.2.trans he.symm⟩)
  have h2 := (priceLottery_cdf (a := a) hx hx1 hlam hK hdx).2 ((xFull lam a + 1) / 2) ⟨by linarith, by linarith⟩
  have h3 : Real.log (xFull lam a) < Real.log ((xFull lam a + 1) / 2) := Real.log_lt_log hx (by linarith)
  have h4 : Real.log ((xFull lam a + 1) / 2) < 0 := Real.log_neg (by linarith) (by linarith)
  have h5 : (priceLottery (a := a) hx hx1 hlam hK hdx).cdf ((xFull lam a + 1) / 2) =
      (Measure.dirac (max a (lam / (1 + lam)))).real (Set.Iic ((xFull lam a + 1) / 2)) := by
    unfold Lottery.cdf
    change (priceLaw lam (xFull lam a) + 0).real _ = _
    rw [add_zero, ← h1]; rfl
  rw [h2, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic] at h5
  by_cases h6 : max a (lam / (1 + lam)) ∈ Set.Iic ((xFull lam a + 1) / 2)
  · rw [Set.indicator_of_mem h6] at h5
    simp only [Pi.one_apply, ENNReal.toReal_one] at h5
    nlinarith [mul_pos hlam (neg_pos.2 h4)]
  · rw [Set.indicator_of_notMem h6] at h5
    simp only [ENNReal.toReal_zero] at h5
    nlinarith [mul_lt_mul_of_pos_left h3 hlam]

end price

/-! ### The reverse order of the formats -/

/-- **Either order of the formats is possible in the middle regime.** Theorem 1 gives an optimal lottery that uses
`Vick` below the switch and `Pool` above it. The optimal lottery with the largest CDF, given by the second bound in (B-10),
uses `Pool` below its switch and `Vick` above it, and both formats have positive probability. The switch `s` solves
`λN(a/s)=Θ(a)` with `N=D(H_P-H_V)`. -/
theorem reverse_order (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (h1 : aLow n k lam < a) (h2 : a < aHigh n k lam) :
    ∃ ℓ : Lottery a 1, OptLottery (n := n) (k := k) lam ha0 ha1.le hkn.le ℓ ∧ ℓ.KV ≠ 0 ∧ ℓ.KP ≠ 0 ∧
      (∀ t ∈ Set.Ioo a 1, ℓ.cdf t = min (lam * HP n k (a / t)) (lam * HV n k (a / t) + Theta n k lam a / D n k (a / t))) ∧
      (∀ ℓ' : Lottery a 1, OptLottery (n := n) (k := k) lam ha0 ha1.le hkn.le ℓ' → ∀ t ∈ Set.Ioo a 1, ℓ'.cdf t ≤ ℓ.cdf t) ∧
      ∃ s ∈ Set.Ioo a 1, (∀ᵐ t ∂ℓ.KP, t ≤ s) ∧ (∀ᵐ t ∂ℓ.KV, s ≤ t) ∧
        lam * (D n k (a / s) * (HP n k (a / s) - HV n k (a / s))) = Theta n k lam a := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  set x := xOpt n k lam a
  set c := cOpt n k lam a
  have hu : erU x c = a := by rw [erU_table hk hkn hlam, (table_mid h1 h2).2.1]
  have hsl := slacks (a := a) hk hkn hlam ha1
  obtain ⟨ℓ, gV, gP, Co, hcdf, eV, eP⟩ := H.exists_upper
  have hop : OptLottery (n := n) (k := k) lam ha0 ha1.le hkn.le ℓ :=
    (optLottery_iff_loss hk hkn hlam ha0 ha1 ℓ).2 fun F hF => (H.control_worst Co hF).1
  have dens0 : ∀ {g : ℝ → ℝ}, (∀ t, 0 ≤ g t) → IntegrableOn g (Set.Ioo a 1) →
      (volume.restrict (Set.Ioo a 1)).withDensity (fun t => ENNReal.ofReal (g t)) = 0 →
      ∀ᵐ t ∂(volume.restrict (Set.Ioo a 1)), g t = 0 := fun {g} h0 hi hz => by
    rw [withDensity_eq_zero_iff hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at hz
    filter_upwards [hz] with t ht
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 ht) (h0 t)
  have int0 : ∀ {f g : ℝ → ℝ}, (∀ᵐ t ∂(volume.restrict (Set.Ioo a 1)), g t = 0) →
      ∫ t in a..1, f t * g t = 0 := fun {f g} h0 => by
    rw [intervalIntegral.integral_of_le ha1.le, integral_Ioc_eq_integral_Ioo, integral_eq_zero_of_ae]
    filter_upwards [h0] with t ht; rw [ht, mul_zero]; rfl
  have hV0 : ℓ.KV ≠ 0 := fun h0 => by
    have h3 := Co.has.eqV
    rw [h0, ENNReal.ofReal_zero, zero_smul, zero_add] at h3
    have h4 := H.weight_V Co
    rw [hu, int0 (dens0 Co.has.nnV Co.has.iV h3.symm)] at h4
    exact absurd (hsl.2.2.2.1 h4.symm) (not_le.2 h2)
  have hP0 : ℓ.KP ≠ 0 := fun h0 => by
    have h3 := Co.has.eqP
    rw [h0] at h3
    have h4 := H.weight_P Co
    rw [hu, int0 (dens0 Co.has.nnP Co.has.iP h3.symm)] at h4
    exact absurd (hsl.2.2.1.1 h4.symm) (not_le.2 h1)
  have supp : ∀ {g : ℝ → ℝ} {S : Set ℝ}, Measurable g → MeasurableSet S → (∀ t, t ∉ S → g t = 0) →
      ∀ᵐ t ∂((volume.restrict (Set.Ioo a 1)).withDensity fun t => ENNReal.ofReal (g t)), t ∈ S := fun {g S} hg hS h0 => by
    rw [ae_withDensity_iff hg.ennreal_ofReal]
    refine Eventually.of_forall fun t ht => ?_
    by_contra hc
    rw [h0 t hc] at ht; simp at ht
  have hUS := H.measurableSet_US
  have sV : ∀ᵐ t ∂ℓ.KV, t ∈ US n k lam x c := by
    rw [Co.has.eqV, ENNReal.ofReal_zero, zero_smul, zero_add]
    refine supp Co.has.mV hUS fun t ht => ?_
    rw [eV]; unfold uV; rw [if_neg fun h => ht h.2]
  have sP : ∀ᵐ t ∂ℓ.KP, t ∈ Set.Ioo a 1 \ US n k lam x c := by
    rw [Co.has.eqP]
    refine supp Co.has.mP (measurableSet_Ioo.diff hUS) fun t ht => ?_
    rw [eP]; unfold uP; rw [if_neg fun h => ht ⟨by rw [← hu]; exact h.1, h.2⟩]
  have hne : ∀ {μ : Measure ℝ}, μ ≠ 0 → ∀ {S : Set ℝ}, (∀ᵐ t ∂μ, t ∈ S) → S.Nonempty := fun {μ} h0 {S} hS => by
    haveI : NeBot (ae μ) := ae_neBot.2 h0
    exact hS.exists
  have hUne := hne hV0 sV
  have hbd : BddBelow (US n k lam x c) := ⟨a, fun t ht => by rw [← hu]; exact ht.1.1.le⟩
  have hup : ∀ t ∈ Set.Ioo a 1, t ∉ US n k lam x c → ∀ y ∈ US n k lam x c, t ≤ y := fun t ht hnt y hy => by
    by_contra hc
    refine hnt ⟨by rw [hu]; exact ht, le_trans hy.2 (H.U_cmp_strictMonoOn.monotoneOn hy.1 (by rw [hu]; exact ht) (not_le.1 hc).le)⟩
  obtain ⟨t₁, ht1, ht1'⟩ := hne hP0 sP
  obtain ⟨t₂, ht2⟩ := hUne
  have hapos : 0 < a := (aLow_spec hk hkn hlam).1.1.trans h1
  have hxd : x = a := (table_mid h1 h2).1
  have hc0 : c = 0 := (table_mid h1 h2).2.2
  have hq : ∀ t, qs x c t = a / t := fun t => by rw [hxd, hc0]; unfold qs; ring
  set s := sInf (US n k lam x c) with hs
  have hsd : s ∈ Set.Ioo a 1 := ⟨ht1.1.trans_le (le_csInf ⟨t₂, ht2⟩ (hup t₁ ht1 ht1')), (csInf_le hbd ht2).trans_lt ht2.1.2⟩
  refine ⟨ℓ, hop, hV0, hP0, fun t ht => ?_, fun ℓ' h' t ht => ?_, s, hsd,
    sP.mono fun t ht => le_csInf ⟨t₂, ht2⟩ (hup t ht.1 ht.2), sV.mono fun t ht => csInf_le hbd ht, ?_⟩
  · rw [hcdf t ⟨by rw [hu]; exact ht.1.le, ht.2⟩]
    unfold Gup UP UV; rw [hq, hxd]
  · obtain ⟨gV', gP', Co'⟩ := H.control_of_optimal ha0 (cOpt_nonneg hk hkn hlam) ℓ'
      ((optLottery_iff_loss hk hkn hlam ha0 ha1 ℓ').1 h')
    have ht' : t ∈ Set.Ioo (erU x c) 1 := by rw [hu]; exact ht
    obtain ⟨-, -, a3, a4⟩ := H.cdf_bounds Co' ht'
    rw [hcdf t ⟨ht'.1.le, ht'.2⟩]
    exact le_min a3 a4
  · set φ : ℝ → ℝ := fun t => lam * (D n k (a / t) * (HP n k (a / t) - HV n k (a / t))) with hφ
    have hs0 : 0 < s := hapos.trans hsd.1
    have hqs : a / s ∈ Set.Ioo 0 1 := ⟨div_pos hapos hs0, (div_lt_one hs0).2 hsd.1⟩
    have hφc : ContinuousAt φ s := by
      have e : ContinuousAt (fun t => a / t) s := continuousAt_const.div continuousAt_id hs0.ne'
      exact continuousAt_const.mul (((continuous_D (n := n) (k := k)).continuousAt.comp e).mul
        ((((hasDerivAt_HP hk hkn hqs.1 hqs.2).continuousAt).comp e).sub (((hasDerivAt_HV hk hkn hqs.1 hqs.2).continuousAt).comp e)))
    have hval : ∀ t ∈ Set.Ioo a 1, (t ∈ US n k lam x c ↔ Theta n k lam a ≤ φ t) := fun t ht => by
      have ht' : t ∈ Set.Ioo (erU x c) 1 := by rw [hu]; exact ht
      have e := H.UP_sub_UV ht'
      have : t ∈ US n k lam x c ↔ 0 ≤ D n k (qs x c t) * (UP n k lam x c t - UV n k lam x c t) :=
        ⟨fun h => h.2, fun h => ⟨ht', h⟩⟩
      rw [this, e, hq, hxd]
      simp only [hφ]
      constructor <;> intro h <;> linarith
    refine le_antisymm ?_ ?_
    · refine le_of_tendsto (hφc.tendsto.mono_left nhdsWithin_le_nhds : Tendsto φ (𝓝[<] s) (𝓝 (φ s))) ?_
      filter_upwards [Ioo_mem_nhdsLT hsd.1] with t ht
      by_contra hcon
      exact not_le.2 ht.2 (csInf_le hbd ((hval t ⟨ht.1, ht.2.trans hsd.2⟩).2 (not_le.1 hcon).le))
    · refine ge_of_tendsto (hφc.tendsto.mono_left nhdsWithin_le_nhds : Tendsto φ (𝓝[>] s) (𝓝 (φ s))) ?_
      filter_upwards [Ioo_mem_nhdsGT hsd.2] with t ht
      have htd : t ∈ Set.Ioo a 1 := ⟨hsd.1.trans ht.1, ht.2⟩
      refine (hval t htd).1 ?_
      by_contra hcon
      exact not_le.2 ht.1 (le_csInf ⟨t₂, ht2⟩ (hup t htd hcon))

/-! ### Sharpness of the revenue bound -/

/-- **The bound `Ψ` of Section 4.1 is sharp against the law that yields it.** For `0<x<1` and `c=(a-x)₊/(1-x)`, the reserve
`u=max{x,a}` is a best response to the law with these parameters and brings the loss down to `Ψ_a(x)`. -/
theorem bound_sharp (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 ≤ a) (ha1 : a < 1) (hx : 0 < x) (hx1 : x < 1) (lam : ℝ) :
    let F := erLaw x (max (a - x) 0 / (1 - x))
    IsLaw a 1 F ∧ (∀ M : Mechanism n k a 1, ((Psi n k lam a x : ℝ) : EReal) ≤ loss lam M F) ∧
      loss lam (vick n k ha0 ha1.le hkn.le (max x a) ⟨le_max_right _ _, max_le hx1.le ha1.le⟩).toMechanism F =
        ((Psi n k lam a x : ℝ) : EReal) := by
  intro F
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  have hc0 : 0 ≤ max (a - x) 0 / (1 - x) := div_nonneg (le_max_right _ _) h1x.le
  have hc1 : max (a - x) 0 / (1 - x) < 1 := by
    rw [div_lt_one h1x]; exact max_lt (by linarith) h1x
  have hu := erU_floor (a := a) hx hx1
  have ha' : a ≤ erU x (max (a - x) 0 / (1 - x)) := by rw [hu]; exact le_max_right _ _
  have hF : IsLaw a 1 F := isLaw_erLaw hx hx1.le hc1 ha'
  refine ⟨hF, fun M => psi_le_loss M hkn.le ha0 hx hx1.le hc0 hc1 ha' lam, ?_⟩
  unfold vick
  rw [loss_lottery ha0 _ hkn.le _ lam hF, lotLoss_fixed, EReal.coe_eq_coe_iff,
    Bench_erLaw (a := a) hx hx1.le hc1 hkn.le ha',
    RV_erLaw hx hx1.le hc1 ⟨hu.le, max_le hx1.le ha1.le⟩]
  have e : qs x (max (a - x) 0 / (1 - x)) (max x a) = 1 := by rw [← hu]; exact qs_u hx hc1
  rw [e, A_one hkn.le]
  unfold Psi psi; ring

/-! ### The expectation defining revenue -/

/-- **Section 2.** Individual rationality bounds the positive part of total payments, so expected revenue is well defined in
`[-∞,∞)` for every mechanism and every law: the convention for `∞-∞` in `eexp` is never used. -/
theorem revenue_posPart_finite (ha : 0 ≤ a) (M : Mechanism n k a b) {F : Measure ℝ} (hF : IsLaw a b F) :
    ∫⁻ v, ENNReal.ofReal (∑ i, M.p v i) ∂(iid n F) < ⊤ := by
  haveI := hF.prob
  calc _ ≤ ∫⁻ _v, ENNReal.ofReal (n * b) ∂(iid n F) := by
        refine lintegral_mono_ae (hF.ae_box.mono fun v hv => ENNReal.ofReal_le_ofReal ?_)
        calc ∑ i, M.p v i ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => by
              have h1 := M.ir v hv i
              have h2 := M.x_le_one v hv i
              have h3 := M.x_nonneg v hv i
              have h4 := hv i
              nlinarith [h4.1, h4.2, mul_le_mul_of_nonneg_left h2 (ha.trans h4.1)]
          _ = n * b := by simp
    _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end RMUA
