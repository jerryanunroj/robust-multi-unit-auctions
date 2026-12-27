import RobustMultiUnitAuctions.DemandModel

/-!
# Proposition 2: demand for several units (Proposition 2)

As in the paper, `d` is the number of units that a buyer wants, `a` the lowest value, `k' = ⌊k/d⌋` and `θ = k/d - k'`.
In Lean the last two are `k / d` and `(k % d) / d`. All functions are the averages
in Appendix A.3 with weights `1-θ` and `θ` on `k'` and `k'+1` units, which `par` collects.
-/

namespace RMUA.Dem
open Finset MeasureTheory Set Filter Topology

variable {n k d : ℕ} {a lam : ℝ}

/-- Nature's law `F⋆`. -/
noncomputable def Fstar (P : Par) (lam a : ℝ) : Measure ℝ := erLaw (xOpt P lam a) (cOpt P lam a)

section switch
variable {P : Par} {x c : ℝ}

/-- The rule that uses Vickrey exactly when its term in (A-5) is at least as large. -/
theorem formatRule_ge (H : ThrHyp P lam a x c) :
    FormatRule P lam x c
      (Set.Ioo (erU x c) 1 ∩ {t | Delta P lam x ≥ lam * Gam P (qs x c t)}) := by
  refine ⟨?_, fun t ht h => ⟨ht, ((H.GP_lt_GV_iff ht).1 h).le⟩, fun t ht h h2 => ?_⟩
  · refine (Set.OrdConnected.measurableSet ⟨fun s hs t ht z hz => ⟨⟨hs.1.1.trans_le hz.1, hz.2.trans_lt ht.1.2⟩, ?_⟩⟩)
    have hz1 : z ∈ Set.Ioo (erU x c) 1 := ⟨hs.1.1.trans_le hz.1, hz.2.trans_lt ht.1.2⟩
    have := H.cmp_strictMonoOn.monotoneOn hz1 ht.1 hz.2
    have h3 : Delta P lam x ≥ lam * Gam P (qs x c t) := ht.2
    change Delta P lam x ≥ lam * Gam P (qs x c z)
    simp only at this; linarith
  · have h3 : Delta P lam x ≥ lam * Gam P (qs x c t) := h2.2
    linarith [(H.GV_lt_GP_iff ht).1 h]

/-- The single switch in the middle regime: if both slacks are positive the formats switch exactly
once, from Vickrey to pooling. -/
theorem ThrHyp.exists_switch (H : ThrHyp P lam a x c) (hT : 0 < Theta P lam x)
    (hD : 0 < Delta P lam x) :
    ∃! s, s ∈ Set.Ioo (erU x c) 1 ∧ (∀ t ∈ Set.Ioo (erU x c) s, GP P lam x c t < GV P lam x c t) ∧
      GV P lam x c s = GP P lam x c s ∧
      ∀ t ∈ Set.Ioo s 1, GV P lam x c t < GP P lam x c t := by
  have hDx := D_pos P H.hx.le H.hx1
  have hJx := J_pos P H.hx.le H.hx1
  have hu1 := H.u_lt_one
  set f := fun t => lam * Gam P (qs x c t) - Delta P lam x with hf
  have hcont : ∀ t ∈ Set.Ioc (erU x c) 1, ContinuousAt f t := by
    intro t ht
    have hq0 := qs_pos H.hx H.hc ht.1.le
    have hq1 : qs x c t < 1 := by
      have := qs_strictAntiOn H.hx H.hc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.1.le) ht.1
      rwa [qs_u H.hx H.hc] at this
    exact ((ContinuousAt.comp (f := qs x c) (g := Gam P)
      (hasDerivAt_Gam P hq0 hq1).continuousAt
      (hasDerivAt_qs H.hx H.hc ht.1.le).continuousAt).const_mul lam).sub continuousAt_const
  have h1 : 0 < f 1 := by
    simp only [hf, qs_one H.hc]
    rw [H.lam_Gam_x]; positivity
  have h3 : Tendsto (qs x c) (𝓝[>] (erU x c)) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (hasDerivAt_qs H.hx H.hc (t := erU x c) le_rfl).continuousAt.tendsto
      rw [qs_u H.hx H.hc] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hu1] with t ht using (H.qmem ht).2
  have h4 : Tendsto f (𝓝[>] (erU x c)) (𝓝 (-Delta P lam x)) := by
    simpa using (((tendsto_Gam_one P).comp h3).const_mul lam).sub_const (Delta P lam x)
  obtain ⟨t0, h5, h6⟩ := ((h4.eventually_lt_const (neg_lt_zero.2 hD)).and
    (Ioo_mem_nhdsGT hu1)).exists
  obtain ⟨t1, h7, h8⟩ := ((((hcont 1 ⟨hu1, le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))).eventually_const_lt h1).and
    (Ioo_mem_nhdsLT h6.2)).exists
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h8.1.le (fun t ht =>
    (hcont t ⟨h6.1.trans_le ht.1, ht.2.trans h8.2.le⟩).continuousWithinAt) ⟨h5.le, h7.le⟩
  have hs1 : s ∈ Set.Ioo (erU x c) 1 := ⟨h6.1.trans_le hs.1, hs.2.trans_lt h8.2⟩
  have eq_iff : ∀ t ∈ Set.Ioo (erU x c) 1, GV P lam x c t = GP P lam x c t ↔ f t = 0 := by
    intro t ht
    have e1 := H.GP_lt_GV_iff ht
    have e2 := H.GV_lt_GP_iff ht
    simp only [hf]
    constructor
    · intro h
      have h9 : ¬ _ := fun h' => absurd (e1.2 h') (by rw [h]; exact lt_irrefl _)
      have h10 : ¬ _ := fun h' => absurd (e2.2 h') (by rw [h]; exact lt_irrefl _)
      linarith [not_lt.1 h9, not_lt.1 h10]
    · intro h
      refine le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)
      · linarith [e1.1 h']
      · linarith [e2.1 h']
  refine ⟨s, ⟨hs1, fun t ht => ?_, (eq_iff s hs1).2 hs0, fun t ht => ?_⟩, ?_⟩
  · have ht1 : t ∈ Set.Ioo (erU x c) 1 := ⟨ht.1, ht.2.trans hs1.2⟩
    have := H.cmp_strictMonoOn ht1 hs1 ht.2
    rw [H.GP_lt_GV_iff ht1]
    simp only [hf] at hs0; simp only at this; linarith
  · have ht1 : t ∈ Set.Ioo (erU x c) 1 := ⟨hs1.1.trans ht.1, ht.2⟩
    have := H.cmp_strictMonoOn hs1 ht1 ht.1
    rw [H.GV_lt_GP_iff ht1]
    simp only [hf] at hs0; simp only at this; linarith
  · rintro s' ⟨hs', -, h9, -⟩
    refine H.cmp_strictMonoOn.injOn hs' hs1 ?_
    exact ((eq_iff s' hs').1 h9).trans hs0.symm

end switch

section
variable (hd : 1 ≤ d) (hdk : d ≤ k) (hk : k < n * d)

/-- The auction of Theorem 1 when each buyer wants up to `d` units. -/
noncomputable def MstarU (hdk : d ≤ k) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) {S : Set ℝ}
    (hS : FormatRule (par n k d hd hdk hk) lam (xOpt (par n k d hd hdk hk) lam a)
      (cOpt (par n k d hd hdk hk) lam a) S) : UnitCoinMechanism n k d a 1 :=
  unitAuction hd hk ha0 ha1.le (thrLottery (thrHyp_opt hlam ha1) hS)

/-- **Proposition 2, the saddle point.** Let `1≤d≤k<nd`, `0≤a<1` and `λ>0`. The auction is truthful for
every realization of its coins. It and `F⋆` satisfy both saddle inequalities against every law and
every mechanism, the value is `d V` with `V` from (A-6), `F⋆` is the only worst law for the auction,
and it is worst for every other optimal mechanism. -/
theorem proposition2 (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) {S : Set ℝ}
    (hS : FormatRule (par n k d hd hdk hk) lam (xOpt (par n k d hd hdk hk) lam a)
      (cOpt (par n k d hd hdk hk) lam a) S) :
    let P := par n k d hd hdk hk
    let M := MstarU hd hk hdk hlam ha0 ha1 hS
    let V : EReal := ((d * Vopt P lam a : ℝ) : EReal)
    let F := Fstar P lam a
    M.ExPostTruthful ∧ IsLaw a 1 F ∧ lossU lam M.toUnit F = V ∧
    (∀ F' ∈ Laws a 1, lossU lam M.toUnit F' ≤ V) ∧
    (∀ F' ∈ Laws a 1, lossU lam M.toUnit F' = V → F' = F) ∧
    (∀ M' : UnitMechanism n k d a 1, V ≤ lossU lam M' F) ∧
    valueU n k d a 1 lam = V ∧ IsOptimalU lam M.toUnit ∧
    ∀ M' : UnitMechanism n k d a 1, IsOptimalU lam M' →
      lossU lam M' F = V ∧ worstLossU lam M' = V := by
  intro P M V F
  have H : ThrHyp P lam a (xOpt P lam a) (cOpt P lam a) := thrHyp_opt hlam ha1
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hF : IsLaw a 1 F := isLaw_erLaw H.hx H.hx1.le H.hc H.ha
  have hstar : lotLoss P a 1 lam (thrLottery H hS) F = Vopt P lam a := H.lotLoss_star hS
  have hl : ∀ F' ∈ Laws a 1, lossU lam M.toUnit F' =
      ((d * lotLoss P a 1 lam (thrLottery H hS) F' : ℝ) : EReal) := fun F' hF' =>
    lossU_unitAuction hd hdk hk ha0 ha1.le _ lam hF'
  have h1 : ∀ F' ∈ Laws a 1, lossU lam M.toUnit F' ≤ V := fun F' hF' => by
    rw [hl F' hF', EReal.coe_le_coe_iff, ← hstar]
    exact mul_le_mul_of_nonneg_left (H.worst hS hF').1 h0.le
  have h2 : ∀ M' : UnitMechanism n k d a 1, V ≤ lossU lam M' F := fun M' =>
    psi_le_lossU hd hdk hk M' ha0 H.hx H.hx1.le (cOpt_nonneg ha1) H.hc H.ha lam
  have h3 := saddle_valueU hF h1 h2
  refine ⟨unitAuction_truthful hd hk ha0 ha1.le _, hF, ?_, h1, fun F' hF' h => ?_, h2, h3.1,
    h3.2.2.1, h3.2.2.2⟩
  · rw [hl F hF, hstar]
  · rw [hl F' hF', EReal.coe_eq_coe_iff, ← hstar] at h
    exact (H.worst hS hF').2 (mul_left_cancel₀ h0.ne' h)

end

section
variable {P : Par} (hlam : 0 < lam) (ha1 : a < 1)
include hlam ha1

/-- The rule that uses Vickrey exactly when its term in (A-5) is at least as large, so a format rule
always exists. -/
theorem exists_formatRule : ∃ S, FormatRule P lam (xOpt P lam a) (cOpt P lam a) S := by
  have H : ThrHyp P lam a (xOpt P lam a) (cOpt P lam a) := thrHyp_opt hlam ha1
  exact ⟨_, formatRule_ge H⟩

/-- Nature's law: survival function (3) and atom of size `μ` at one. -/
theorem proposition2_law :
    IsLaw a 1 (Fstar P lam a) ∧
    (∀ t, t < uOpt P lam a → tail (Fstar P lam a) t = 1) ∧
    (∀ t, uOpt P lam a ≤ t → t < 1 → tail (Fstar P lam a) t =
      (uOpt P lam a - cOpt P lam a) / (t - cOpt P lam a)) ∧
    (∀ t, 1 ≤ t → tail (Fstar P lam a) t = 0) ∧
    (Fstar P lam a).real {1} = xOpt P lam a := by
  have H : ThrHyp P lam a (xOpt P lam a) (cOpt P lam a) := thrHyp_opt hlam ha1
  have hu := erU_table (P := P) hlam ha1
  have hF : IsLaw a 1 (Fstar P lam a) := isLaw_erLaw H.hx H.hx1.le H.hc H.ha
  refine ⟨hF, fun t ht => ?_, fun t ht ht1 => ?_, fun t ht => tail_eq_zero_of_ge hF ht,
    erLaw_atom H.hx H.hx1.le H.hc⟩
  · rw [← hu] at ht
    exact tail_erLaw_low H.hx H.hx1.le H.hc ht.le (ht.trans H.u_lt_one)
  · rw [← hu] at ht ⊢
    rw [Fstar, tail_erLaw_high H.hx H.hx1.le H.hc ht ht1]; unfold erU; ring

/-- The threshold has the CDF `G`, which is continuous on `[u,1]` and ends at one. It starts at zero
unless `a ≥ a̅` and `⌊k/d⌋+1=n`, in which case it may start at `λ/h(1) < 1`. -/
theorem proposition2_lottery {S : Set ℝ}
    (hS : FormatRule P lam (xOpt P lam a) (cOpt P lam a) S) :
    let ℓ := thrLottery (thrHyp_opt (P := P) hlam ha1) hS
    let G := Gthr P lam (xOpt P lam a) (cOpt P lam a)
    (∀ t ∈ Set.Ico a (uOpt P lam a), ℓ.cdf t = 0) ∧
    (∀ t ∈ Set.Ico (uOpt P lam a) 1, ℓ.cdf t = G t) ∧
    ContinuousOn G (Set.Icc (uOpt P lam a) 1) ∧ G 1 = 1 ∧
    G (uOpt P lam a) = (if aHigh P lam ≤ a then lam * HP1 P else 0) ∧ G (uOpt P lam a) < 1 ∧
    (∀ t ∈ Set.Ioo (uOpt P lam a) 1, G t = max (GV P lam (xOpt P lam a) (cOpt P lam a) t)
      (GP P lam (xOpt P lam a) (cOpt P lam a) t)) := by
  have H : ThrHyp P lam a (xOpt P lam a) (cOpt P lam a) := thrHyp_opt hlam ha1
  have hu := erU_table (P := P) hlam ha1
  obtain ⟨-, -, -, s4⟩ := slacks (P := P) (a := a) hlam ha1
  intro ℓ G
  rw [← hu]
  refine ⟨fun t ht => H.cdf_low hS ht.1 ht.2, fun t ht => H.cdf_eq_Gthr hS ht, H.continuousOn_Gthr,
    H.Gthr_one, ?_, ?_, fun t ht => Gthr_eq ht⟩
  · change Gthr P lam _ _ _ = _
    rw [ThrHyp.Gthr_u]; unfold atom; simp only [s4]
  · change Gthr P lam _ _ _ < 1
    rw [ThrHyp.Gthr_u]; exact H.atom_lt_one

/-- The formats in the three regimes. For `a ≤ a̲` only Vickrey is used. For `a ≥ a̅` a threshold above
the floor is a pooling threshold, and at the floor both formats are the auction without a reserve
(`pool_floor_iff`). For `a̲<a<a̅` there is one switch, from Vickrey to pooling, and both formats have
positive probability. -/
theorem proposition2_formats {S : Set ℝ}
    (hS : FormatRule P lam (xOpt P lam a) (cOpt P lam a) S) :
    let ℓ := thrLottery (thrHyp_opt (P := P) hlam ha1) hS
    let GV' := GV P lam (xOpt P lam a) (cOpt P lam a)
    let GP' := GP P lam (xOpt P lam a) (cOpt P lam a)
    (a ≤ aLow P lam → ℓ.KP = 0) ∧ (aHigh P lam ≤ a → ∀ᵐ s ∂ℓ.KV, s = a) ∧
    (aLow P lam < a → a < aHigh P lam →
      (∃! s, s ∈ Set.Ioo a 1 ∧ (∀ t ∈ Set.Ioo a s, GP' t < GV' t) ∧ GV' s = GP' s ∧
        ∀ t ∈ Set.Ioo s 1, GV' t < GP' t) ∧ ℓ.KV ≠ 0 ∧ ℓ.KP ≠ 0) := by
  have H : ThrHyp P lam a (xOpt P lam a) (cOpt P lam a) := thrHyp_opt hlam ha1
  obtain ⟨s1, s2, s3, s4⟩ := slacks (P := P) (a := a) hlam ha1
  intro ℓ GV' GP'
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [H.ae_KP hS] with t ht
    refine ht.2 (hS.vick t ht.1 ((H.GP_lt_GV_iff ht.1).2 ?_))
    have h1 := H.lam_Gam_x
    rw [s3.2 h, mul_zero, zero_div] at h1
    have h2 := Gam_strictAntiOn P ⟨H.hx, H.hx1⟩ (H.qmem ht.1) (qs_mem H.hx H.hc ht.1).1
    linarith [mul_lt_mul_of_pos_left h2 hlam]
  · filter_upwards [H.ae_KV hS] with t ht
    refine ht.elim (fun ht => absurd ht.2 ?_) (fun ht => ht.2)
    refine hS.pool t ht.1 ((H.GV_lt_GP_iff ht.1).2 ?_)
    rw [s4.2 h]
    exact mul_pos hlam (Gam_pos P (H.qmem ht.1).1 (H.qmem ht.1).2)
  · have hT : 0 < Theta P lam (xOpt P lam a) :=
      lt_of_le_of_ne s1 fun h1 => not_le.2 h (s3.1 h1.symm)
    have hD : 0 < Delta P lam (xOpt P lam a) :=
      lt_of_le_of_ne s2 fun h1 => not_le.2 h' (s4.1 h1.symm)
    have hsw := H.exists_switch hT hD
    have hu : erU (xOpt P lam a) (cOpt P lam a) = a := by
      rw [erU_table (P := P) hlam ha1, (table_mid h h').2.1]
    rw [hu] at hsw
    refine ⟨hsw, ?_, ?_⟩
    · obtain ⟨s, ⟨hs, h1, -, -⟩, -⟩ := hsw
      intro h0
      -- the CDF at `s` is positive, but only Vickrey thresholds lie below `s`
      have hc := H.cdf_eq_Gthr hS (t := s) ⟨by rw [hu]; exact hs.1.le, hs.2⟩
      have hpos := H.Gthr_pos (t := s) (by rw [hu]; exact hs)
      have h2 : ℓ.KP (Iic s) = 0 := by
        have h3 : ∀ᵐ t ∂ℓ.KP, t ∈ Iic s → t = s := by
          filter_upwards [H.ae_KP hS] with t ht hts
          by_contra hne
          have h4 : t ∈ Set.Ioo a s := ⟨hu ▸ ht.1.1, lt_of_le_of_ne hts hne⟩
          exact ht.2 (hS.vick t ht.1 (h1 t h4))
        have h5 : ℓ.KP {s} = 0 := by
          change (thrLottery _ _).KP {s} = 0
          rw [(H.has hS).eqP]
          exact withDensity_absolutelyContinuous _ _ (by simp)
        refine le_antisymm ?_ (zero_le _)
        rw [← h5]
        exact measure_mono_ae (h3.mono fun t ht hts => ht hts)
      have h6 : ℓ.cdf s = 0 := by
        unfold Lottery.cdf; rw [h0, zero_add, measureReal_def, h2]; rfl
      have h7 : (thrLottery H hS).cdf s = 0 := h6
      linarith
    · obtain ⟨s, ⟨hs, -, -, h1⟩, -⟩ := hsw
      intro h0
      have hc := H.cdf_eq_Gthr hS (t := s) ⟨by rw [hu]; exact hs.1.le, hs.2⟩
      have hlt1 : Gthr P lam (xOpt P lam a) (cOpt P lam a) s < 1 := by
        have e1 := H.integral_dens_part_eq hS (p := s) (t := 1) ⟨by rw [hu]; exact hs.1, hs.2⟩
          hs.2.le le_rfl
        rw [H.Gthr_one] at e1
        have : 0 < ∫ t in s..1, (dV P lam (xOpt P lam a) (cOpt P lam a) S t +
            dP P lam (xOpt P lam a) (cOpt P lam a) S t) := by
          refine intervalIntegral.intervalIntegral_pos_of_pos_on (H.ii_dens hS _ _) (fun t ht => ?_) hs.2
          have ht' : t ∈ Set.Ioo (erU (xOpt P lam a) (cOpt P lam a)) 1 := by
            rw [hu]; exact ⟨hs.1.trans ht.1, ht.2⟩
          refine add_pos_of_nonneg_of_pos (H.dV_nonneg t) ?_
          unfold dP; rw [if_pos ⟨ht', hS.pool t ht' (h1 t ht)⟩]
          have h2 := H.h_mul_Gthr_lt ht'
          rw [Gthr_eq ht', max_eq_right (h1 t ht).le] at h2
          exact div_pos (by linarith) (mul_pos (H.tc_pos ht'.1.le)
            (gam_pos P (H.qmem ht').1.le (H.qmem ht').2))
        linarith
      have h2 : ℓ.KV (Ioi s) = 0 := by
        have h3 : ∀ᵐ t ∂ℓ.KV, t ∉ Ioi s := by
          filter_upwards [H.ae_KV hS] with t ht hts
          replace ht := ht.resolve_right fun h9 => h9.1 (if_neg hD.ne')
          exact hS.pool t ht.1 (h1 t ⟨hts, ht.1.2⟩) ht.2
        rw [ae_iff] at h3; simpa using h3
      have h6 : ℓ.cdf s = 1 := by
        unfold Lottery.cdf
        have h7 : (ℓ.KV + ℓ.KP) (Ioi s) = 0 := by rw [h0, add_zero, h2]
        rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def, h7]; simp
      have h7 : (thrLottery H hS).cdf s = 1 := h6
      linarith

end

section cutoffs
variable (hd : 1 ≤ d) (hdk : d ≤ k) (hk : k < n * d)

/-- The condition for the exceptional case in Appendix A.3. -/
theorem aHigh_eq_one (hlam : 0 < lam) : aHigh (par n k d hd hdk hk) lam = 1 ↔
    k / d + 1 = n ∧ ((n : ℝ) - 1) * (n * d - k) ≤ lam * (k - (n - 1) * d) := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [aHigh_eq_one_iff hlam]
  set P := par n k d hd hdk hk with hP
  have hn : P.n = n := rfl
  have hm : P.m = k / d := rfl
  unfold HP1
  by_cases h : k / d + 1 = n
  · rw [if_pos (by rw [hm, hn]; exact h)]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast two_le_n P
    have h1 : 0 < 1 - P.θ := one_sub_pos P
    have hκ := d_mul_κ hd hdk hk
    rw [← hP] at hκ; unfold Par.κ at hκ; rw [hm] at hκ
    have hmr : ((k / d : ℕ) : ℝ) = n - 1 := by rw [← h]; push_cast; ring
    rw [hmr] at hκ
    rw [hn, ← mul_div_assoc, le_div_iff₀ (mul_pos h1 (by linarith)), one_mul]
    have e1 : (k : ℝ) - (n - 1) * d = d * P.θ := by linarith
    have e2 : (n : ℝ) * d - k = d * (1 - P.θ) := by linarith
    rw [e1, e2]
    constructor
    · intro h3; refine ⟨h, ?_⟩
      have := mul_le_mul_of_nonneg_left h3 h0.le; linarith
    · rintro ⟨-, h3⟩
      refine le_of_mul_le_mul_left (a := (d : ℝ)) ?_ h0
      linarith
  · rw [if_neg (by rw [hm, hn]; exact h)]
    simp only [mul_zero, h, false_and, iff_false, not_le]; exact one_pos

/-- **Proposition 2, the cutoffs.** They satisfy `0<a̲<a̅≤1` and depend only on `n`, `k`, `d` and `λ`. If
`d` divides `k` they are those for `k/d` units under unit demand. Otherwise they lie strictly between
those for `⌊k/d⌋` and `⌊k/d⌋+1` units, except that `a̅` may equal one if `⌊k/d⌋+1=n`. For `n` units,
`lowCut` and `highCut` are the values `e^{-1/λ}` and `1` of Appendix A.2. -/
theorem proposition2_cutoffs (hlam : 0 < lam) :
    let P := par n k d hd hdk hk
    (0 < aLow P lam ∧ aLow P lam < aHigh P lam ∧ aHigh P lam ≤ 1) ∧
    (d ∣ k → aHigh P lam < 1 ∧ aLow P lam = RMUA.aLow n (k / d) lam ∧
      aHigh P lam = RMUA.aHigh n (k / d) lam) ∧
    (¬ d ∣ k →
      (lowCut n (k / d) lam < aLow P lam ∧ aLow P lam < lowCut n (k / d + 1) lam) ∧
      highCut n (k / d) lam < aHigh P lam ∧
      (aHigh P lam < highCut n (k / d + 1) lam ∨ (k / d + 1 = n ∧ aHigh P lam = 1))) := by
  intro P
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hmn : k / d < n := P.hmn
  refine ⟨⟨(aLow_spec hlam).1.1, aLow_lt_aHigh hlam, aHigh_mem.2⟩, fun h => ?_, fun h => ?_⟩
  · have hθ : P.θ = 0 := by simp [P, par, Nat.mod_eq_zero_of_dvd h]
    have h1 := cutoffs_whole hlam hθ
    have e1 : lowCut P.n P.m lam = RMUA.aLow n (k / d) lam := if_pos hmn
    have e2 : highCut P.n P.m lam = RMUA.aHigh n (k / d) lam := if_pos hmn
    rw [e1, e2] at h1
    refine ⟨?_, h1⟩
    rw [h1.2]; exact (RMUA.aHigh_spec P.hm hmn hlam).1.2
  · have hθ : 0 < P.θ := by
      have : 0 < k % d := Nat.pos_of_ne_zero fun h1 => h (Nat.dvd_of_mod_eq_zero h1)
      exact div_pos (by exact_mod_cast this) h0
    refine ⟨aLow_between hlam hθ, (aHigh_between hlam hθ).1, ?_⟩
    rcases Nat.lt_or_ge (k / d + 1) n with h1 | h1
    · exact Or.inl ((aHigh_between hlam hθ).2 h1)
    · have h2 : k / d + 1 = n := le_antisymm hmn h1
      rcases (aHigh_mem (P := P) (lam := lam)).2.lt_or_eq with h3 | h3
      · left; unfold highCut; rw [if_neg (by omega)]; exact h3
      · exact Or.inr ⟨h2, h3⟩

/-- In the exceptional case support information is moderate for every `a>a̲`. -/
theorem moderate_of_exceptional {P : Par} (ha1 : a < 1) (h : aHigh P lam = 1) :
    a < aHigh P lam := h ▸ ha1

end cutoffs

end RMUA.Dem
