import RobustMultiUnitAuctions.Cutoffs

/-!
# Theorem 1: the robust multi-unit auction (normalized support `[a,1]`)
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b x c lam : ℝ}

/-! ### Saddle points and values -/

/-- A saddle point identifies the value, and nature's strategy is worst for every optimum. -/
theorem saddle_value {𝓒 : Set (Mechanism n k a b)} {M : Mechanism n k a b} (hM : M ∈ 𝓒)
    {F : Measure ℝ} (hF : F ∈ Laws a b) {V : EReal}
    (h1 : ∀ F' ∈ Laws a b, loss lam M F' ≤ V) (h2 : ∀ M' ∈ 𝓒, V ≤ loss lam M' F) :
    value lam 𝓒 = V ∧ worstLoss lam M = V ∧ IsOptimal lam 𝓒 M ∧
      ∀ M', IsOptimal lam 𝓒 M' → loss lam M' F = V ∧ worstLoss lam M' = V := by
  have hle : ∀ M' ∈ 𝓒, V ≤ worstLoss lam M' := fun M' hM' =>
    (h2 M' hM').trans (le_iSup₂ (f := fun F' _ => loss lam M' F') F hF)
  have hw : worstLoss lam M = V := le_antisymm (iSup₂_le h1) (hle M hM)
  have hv : value lam 𝓒 = V :=
    le_antisymm (hw ▸ iInf₂_le (f := fun M' _ => worstLoss lam M') M hM) (le_iInf₂ hle)
  refine ⟨hv, hw, ⟨hM, hw.trans hv.symm⟩, fun M' hM' => ?_⟩
  have h3 : worstLoss lam M' = V := hM'.2.trans hv
  exact ⟨le_antisymm (h3 ▸ le_iSup₂ (f := fun F' _ => loss lam M' F') F hF) (h2 M' hM'.1), h3⟩

/-- Lotteries over the two formats are truthful for every realization of the coins. -/
theorem lotteryAuction_truthful (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b) :
    (lotteryAuction ha hab hkn ℓ).ExPostTruthful :=
  critMech_exPostTruthful ha hab (ℓ.coinLaw.prod (permLaw n)) (lotteryWins k)
    measurableSet_lotteryWins (fun ω v _ => lotteryWins_cap hkn ω v) monoRule_lottery

/-- The mechanism that runs the threshold lottery with format rule `S`. -/
noncomputable def thrAuction {S : Set ℝ} (ha0 : 0 ≤ a) (H : ThrHyp n k lam a x c)
    (hS : FormatRule n k lam x c S) : CoinMechanism n k a 1 :=
  lotteryAuction ha0 (H.ha.trans H.u_lt_one.le) H.hkn.le (thrLottery H hS)

namespace ThrHyp
variable (H : ThrHyp n k lam a x c) {S : Set ℝ} (hS : FormatRule n k lam x c S)

include H in
theorem isLaw : IsLaw a 1 (erLaw x c) := isLaw_erLaw H.hx H.hx1.le H.hc H.ha

/-- Left inequality in (4), with uniqueness. -/
theorem nature (ha0 : 0 ≤ a) {F : Measure ℝ} (hF : IsLaw a 1 F) :
    loss lam (thrAuction ha0 H hS).toMechanism F ≤ ((psi n k lam x c : ℝ) : EReal) ∧
      (loss lam (thrAuction ha0 H hS).toMechanism F = ((psi n k lam x c : ℝ) : EReal) →
        F = erLaw x c) := by
  unfold thrAuction
  rw [loss_lottery ha0 _ H.hkn.le _ lam hF, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff,
    ← H.lotLoss_star hS]
  exact H.worst hS hF

theorem loss_star (ha0 : 0 ≤ a) :
    loss lam (thrAuction ha0 H hS).toMechanism (erLaw x c) = ((psi n k lam x c : ℝ) : EReal) := by
  unfold thrAuction
  rw [loss_lottery ha0 _ H.hkn.le _ lam H.isLaw, H.lotLoss_star hS]

/-- The seller earns `ck+(1-c)A(x)` under `F⋆`. -/
theorem Rev_star (ha0 : 0 ≤ a) :
    Rev (thrAuction ha0 H hS).toMechanism (erLaw x c) =
      ((c * k + (1 - c) * A n k x : ℝ) : EReal) := by
  have h1 := H.lotLoss_star hS
  unfold thrAuction Rev
  rw [eexp_of_integrable (integrable_sum_p_lottery ha0 _ H.hkn.le _ H.isLaw),
    revenue_lottery ha0 _ H.hkn.le _ H.isLaw, EReal.coe_eq_coe_iff]
  rw [lotLoss, Bench_erLaw H.hx H.hx1.le H.hc H.hkn.le H.ha, psi] at h1
  linarith

end ThrHyp

/-! ### The format rule -/

/-- The rule that uses Vickrey exactly when its term in (A-5) is at least as large. -/
theorem formatRule_ge (H : ThrHyp n k lam a x c) :
    FormatRule n k lam x c
      (Set.Ioo (erU x c) 1 ∩ {t | Delta n k lam x ≥ lam * Gam n k (qs x c t)}) := by
  refine ⟨?_, fun t ht h => ⟨ht, ((H.GP_lt_GV_iff ht).1 h).le⟩, fun t ht h h2 => ?_⟩
  · refine (Set.OrdConnected.measurableSet ⟨fun s hs t ht z hz => ⟨⟨hs.1.1.trans_le hz.1, hz.2.trans_lt ht.1.2⟩, ?_⟩⟩)
    have hz1 : z ∈ Set.Ioo (erU x c) 1 := ⟨hs.1.1.trans_le hz.1, hz.2.trans_lt ht.1.2⟩
    have := H.cmp_strictMonoOn.monotoneOn hz1 ht.1 hz.2
    have h3 : Delta n k lam x ≥ lam * Gam n k (qs x c t) := ht.2
    change Delta n k lam x ≥ lam * Gam n k (qs x c z)
    simp only at this; linarith
  · have h3 : Delta n k lam x ≥ lam * Gam n k (qs x c t) := h2.2
    linarith [(H.GV_lt_GP_iff ht).1 h]

/-- The single switch in the middle regime: if both slacks are positive the formats switch exactly
once, from Vickrey to pooling. -/
theorem ThrHyp.exists_switch (H : ThrHyp n k lam a x c) (hT : 0 < Theta n k lam x)
    (hD : 0 < Delta n k lam x) :
    ∃! s, s ∈ Set.Ioo (erU x c) 1 ∧ (∀ t ∈ Set.Ioo (erU x c) s, GP n k lam x c t < GV n k lam x c t) ∧
      GV n k lam x c s = GP n k lam x c s ∧
      ∀ t ∈ Set.Ioo s 1, GV n k lam x c t < GP n k lam x c t := by
  have hDx := D_pos (n := n) H.hk H.hx.le H.hx1
  have hJx := J_pos H.hk H.hkn H.hx.le H.hx1
  have hu1 := H.u_lt_one
  set f := fun t => lam * Gam n k (qs x c t) - Delta n k lam x with hf
  have hcont : ∀ t ∈ Set.Ioc (erU x c) 1, ContinuousAt f t := by
    intro t ht
    have hq0 := qs_pos H.hx H.hc ht.1.le
    have hq1 : qs x c t < 1 := by
      have := qs_strictAntiOn H.hx H.hc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.1.le) ht.1
      rwa [qs_u H.hx H.hc] at this
    exact ((ContinuousAt.comp (f := qs x c) (g := Gam n k)
      (hasDerivAt_Gam H.hk H.hkn hq0 hq1).continuousAt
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
  have h4 : Tendsto f (𝓝[>] (erU x c)) (𝓝 (-Delta n k lam x)) := by
    simpa using (((tendsto_Gam_one H.hk H.hkn).comp h3).const_mul lam).sub_const (Delta n k lam x)
  obtain ⟨t0, h5, h6⟩ := ((h4.eventually_lt_const (neg_lt_zero.2 hD)).and
    (Ioo_mem_nhdsGT hu1)).exists
  obtain ⟨t1, h7, h8⟩ := ((((hcont 1 ⟨hu1, le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))).eventually_const_lt h1).and
    (Ioo_mem_nhdsLT h6.2)).exists
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h8.1.le (fun t ht =>
    (hcont t ⟨h6.1.trans_le ht.1, ht.2.trans h8.2.le⟩).continuousWithinAt) ⟨h5.le, h7.le⟩
  have hs1 : s ∈ Set.Ioo (erU x c) 1 := ⟨h6.1.trans_le hs.1, hs.2.trans_lt h8.2⟩
  have eq_iff : ∀ t ∈ Set.Ioo (erU x c) 1, GV n k lam x c t = GP n k lam x c t ↔ f t = 0 := by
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

/-! ### Theorem 1 -/

/-- Nature's law `F⋆` in Theorem 1. -/
noncomputable def Fstar (n k : ℕ) (lam a : ℝ) : Measure ℝ := erLaw (xOpt n k lam a) (cOpt n k lam a)

/-- **Proposition A-1, nature's strategy.** `F⋆` is a law on `[a,1]` with the survival function (3)
and an atom of size `x` at one. -/
theorem theorem1_law (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1) :
    IsLaw a 1 (Fstar n k lam a) ∧
    (∀ t, t < uOpt n k lam a → tail (Fstar n k lam a) t = 1) ∧
    (∀ t, uOpt n k lam a ≤ t → t < 1 → tail (Fstar n k lam a) t =
      (uOpt n k lam a - cOpt n k lam a) / (t - cOpt n k lam a)) ∧
    (∀ t, 1 ≤ t → tail (Fstar n k lam a) t = 0) ∧
    (Fstar n k lam a).real {1} = xOpt n k lam a := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hu := erU_table (a := a) hk hkn hlam
  refine ⟨H.isLaw, fun t ht => ?_, fun t ht ht1 => ?_, fun t ht => tail_eq_zero_of_ge H.isLaw ht,
    erLaw_atom H.hx H.hx1.le H.hc⟩
  · rw [← hu] at ht
    exact tail_erLaw_low H.hx H.hx1.le H.hc ht.le (ht.trans H.u_lt_one)
  · rw [← hu] at ht ⊢
    rw [Fstar, tail_erLaw_high H.hx H.hx1.le H.hc ht ht1]; unfold erU; ring

/-- **Proposition A-1, the seller's strategy.** For every format rule `S` that follows the larger term in
(A-5), the threshold has CDF `G` on `[u,1]`, starting at `0` and ending at `1` continuously;
thresholds in `S` run `Vick`, the others run `Pool`. -/
theorem theorem1_lottery (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1) {S : Set ℝ}
    (hS : FormatRule n k lam (xOpt n k lam a) (cOpt n k lam a) S) :
    let ℓ := thrLottery (thrHyp_opt (a := a) hk hkn hlam ha1) hS
    (∀ t ∈ Set.Ico a (uOpt n k lam a), ℓ.cdf t = 0) ∧
    (∀ t ∈ Set.Ico (uOpt n k lam a) 1,
      ℓ.cdf t = Gthr n k lam (xOpt n k lam a) (cOpt n k lam a) t) ∧
    Gthr n k lam (xOpt n k lam a) (cOpt n k lam a) (uOpt n k lam a) = 0 ∧
    Gthr n k lam (xOpt n k lam a) (cOpt n k lam a) 1 = 1 ∧
    ContinuousOn (Gthr n k lam (xOpt n k lam a) (cOpt n k lam a)) (Set.Icc (uOpt n k lam a) 1) ∧
    (∀ᵐ s ∂ℓ.KV, s ∈ Set.Ioo (uOpt n k lam a) 1 ∩ S) ∧
    (∀ᵐ s ∂ℓ.KP, s ∈ Set.Ioo (uOpt n k lam a) 1 ∩ Sᶜ) := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hu := erU_table (a := a) hk hkn hlam
  intro ℓ
  rw [← hu]
  exact ⟨fun t ht => H.cdf_low hS ht.1 ht.2.le, fun t ht => H.cdf_eq_Gthr hS ht, H.Gthr_u,
    H.Gthr_one, H.continuousOn_Gthr, H.ae_KV hS, H.ae_KP hS⟩

/-- The auction `M⋆` of Theorem 1 for a format rule `S`. -/
noncomputable def Mstar (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {S : Set ℝ} (hS : FormatRule n k lam (xOpt n k lam a) (cOpt n k lam a) S) :
    CoinMechanism n k a 1 :=
  thrAuction ha0 (thrHyp_opt (a := a) hk hkn hlam ha1) hS

/-- **Theorem 1 (optimal multi-unit auction) with Proposition A-1, for `k<n`.** Both saddle inequalities (4) against every law
and every mechanism, the value (A-6), optimality of the auction, uniqueness of the worst law, and
the fact that `F⋆` is worst for every optimal mechanism. -/
theorem theorem1 (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {S : Set ℝ} (hS : FormatRule n k lam (xOpt n k lam a) (cOpt n k lam a) S) :
    let M := Mstar hk hkn hlam ha0 ha1 hS
    let V : EReal := ((Vopt n k lam a : ℝ) : EReal)
    M.ExPostTruthful ∧
    loss lam M.toMechanism (Fstar n k lam a) = V ∧
    (∀ F ∈ Laws a 1, loss lam M.toMechanism F ≤ V) ∧
    (∀ F ∈ Laws a 1, loss lam M.toMechanism F = V → F = Fstar n k lam a) ∧
    (∀ M' : Mechanism n k a 1, V ≤ loss lam M' (Fstar n k lam a)) ∧
    value lam (univ : Set (Mechanism n k a 1)) = V ∧
    IsOptimal lam univ M.toMechanism ∧
    ∀ M' : Mechanism n k a 1, IsOptimal lam univ M' →
      loss lam M' (Fstar n k lam a) = V ∧ worstLoss lam M' = V := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  intro M V
  have h2 : ∀ M' : Mechanism n k a 1, V ≤ loss lam M' (Fstar n k lam a) := fun M' =>
    psi_le_loss M' hkn.le ha0 H.hx H.hx1.le (cOpt_nonneg hk hkn hlam) H.hc H.ha lam
  have h1 : ∀ F ∈ Laws a 1, loss lam M.toMechanism F ≤ V := fun F hF => (H.nature hS ha0 hF).1
  have h3 := saddle_value (𝓒 := univ) (mem_univ M.toMechanism) H.isLaw h1 fun M' _ => h2 M'
  exact ⟨lotteryAuction_truthful ha0 ha1.le hkn.le (thrLottery H hS), H.loss_star hS ha0, h1,
    fun F hF => (H.nature hS ha0 hF).2, h2, h3.1, h3.2.2.1, h3.2.2.2⟩

/-- A format rule always exists. -/
theorem exists_formatRule (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1) :
    ∃ S, FormatRule n k lam (xOpt n k lam a) (cOpt n k lam a) S :=
  ⟨_, formatRule_ge (thrHyp_opt (a := a) hk hkn hlam ha1)⟩

/-- **Theorem 1, the formats in the three regimes** (last column of the table in Proposition A-1). For `a ≤ a̲` only `Vick` is used and for `a ≥ a̅` only
`Pool`; for `a̲<a<a̅` there is one switch, from `Vick` to `Pool`, and both have positive probability. -/
theorem theorem1_formats (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1) {S : Set ℝ}
    (hS : FormatRule n k lam (xOpt n k lam a) (cOpt n k lam a) S) :
    let ℓ := thrLottery (thrHyp_opt (a := a) hk hkn hlam ha1) hS
    let GV' := GV n k lam (xOpt n k lam a) (cOpt n k lam a)
    let GP' := GP n k lam (xOpt n k lam a) (cOpt n k lam a)
    (a ≤ aLow n k lam → ℓ.KP = 0) ∧ (aHigh n k lam ≤ a → ℓ.KV = 0) ∧
    (aLow n k lam < a → a < aHigh n k lam →
      (∃! s, s ∈ Set.Ioo a 1 ∧ (∀ t ∈ Set.Ioo a s, GP' t < GV' t) ∧ GV' s = GP' s ∧
        ∀ t ∈ Set.Ioo s 1, GV' t < GP' t) ∧ ℓ.KV ≠ 0 ∧ ℓ.KP ≠ 0) := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hr := aLow_spec hk hkn hlam
  have hρ := aHigh_spec hk hkn hlam
  have hlt := aLow_lt_aHigh hk hkn hlam
  obtain ⟨s1, s2, s3, s4⟩ := slacks (a := a) hk hkn hlam ha1
  intro ℓ GV' GP'
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [H.ae_KP hS] with t ht
    refine ht.2 (hS.vick t ht.1 ((H.GP_lt_GV_iff ht.1).2 ?_))
    have h1 := H.lam_Gam_x
    rw [s3.2 h, mul_zero, zero_div] at h1
    have h2 := Gam_strictAntiOn hk hkn ⟨H.hx, H.hx1⟩ (H.qmem ht.1) (qs_mem H.hx H.hc ht.1).1
    linarith [mul_lt_mul_of_pos_left h2 hlam]
  · rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [H.ae_KV hS] with t ht
    refine hS.pool t ht.1 ((H.GV_lt_GP_iff ht.1).2 ?_) ht.2
    rw [s4.2 h]
    exact mul_pos hlam (Gam_pos hk hkn (H.qmem ht.1).1 (H.qmem ht.1).2)
  · have hT : 0 < Theta n k lam (xOpt n k lam a) :=
      lt_of_le_of_ne s1 fun h1 => not_le.2 h (s3.1 h1.symm)
    have hD : 0 < Delta n k lam (xOpt n k lam a) :=
      lt_of_le_of_ne s2 fun h1 => not_le.2 h' (s4.1 h1.symm)
    have hsw := H.exists_switch hT hD
    have hu : erU (xOpt n k lam a) (cOpt n k lam a) = a := by
      rw [erU_table hk hkn hlam, (table_mid h h').2.1]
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
      have hlt1 : Gthr n k lam (xOpt n k lam a) (cOpt n k lam a) s < 1 := by
        rw [← H.Gthr_one]
        rw [← H.integral_dens_eq hS (t := s) ⟨by rw [hu]; exact hs.1.le, hs.2.le⟩,
          ← H.integral_dens_eq hS (t := 1) ⟨H.u_lt_one.le, le_rfl⟩,
          ← intervalIntegral.integral_add_adjacent_intervals (H.ii_dens hS (by rw [hu]; exact hs.1.le))
            (H.ii_dens hS hs.2.le)]
        have : 0 < ∫ t in s..1, (dV n k lam (xOpt n k lam a) (cOpt n k lam a) S t +
            dP n k lam (xOpt n k lam a) (cOpt n k lam a) S t) := by
          refine intervalIntegral.intervalIntegral_pos_of_pos_on (H.ii_dens hS hs.2.le) (fun t ht => ?_) hs.2
          have ht' : t ∈ Set.Ioo (erU (xOpt n k lam a) (cOpt n k lam a)) 1 := by
            rw [hu]; exact ⟨hs.1.trans ht.1, ht.2⟩
          refine add_pos_of_nonneg_of_pos (H.dV_nonneg t) ?_
          unfold dP; rw [if_pos ⟨ht', hS.pool t ht' (h1 t ht)⟩]
          have h2 := H.h_mul_Gthr_lt ht'
          rw [Gthr, max_eq_right (h1 t ht).le] at h2
          exact div_pos (by linarith) (mul_pos (H.tc_pos ht'.1.le)
            (gam_pos hk hkn (H.qmem ht').1.le (H.qmem ht').2))
        linarith
      have h2 : ℓ.KV (Ioi s) = 0 := by
        have h3 : ∀ᵐ t ∂ℓ.KV, t ∉ Ioi s := by
          filter_upwards [H.ae_KV hS] with t ht hts
          exact hS.pool t ht.1 (h1 t ⟨hts, ht.1.2⟩) ht.2
        rw [ae_iff] at h3; simpa using h3
      have h6 : ℓ.cdf s = 1 := by
        unfold Lottery.cdf
        have h7 : (ℓ.KV + ℓ.KP) (Ioi s) = 0 := by rw [h0, add_zero, h2]
        rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def, h7]; simp
      have h7 : (thrLottery H hS).cdf s = 1 := h6
      linarith

/-- Earnings under `F⋆`: the oracle earns `ck+(1-c)W(x)` and the seller `ck+(1-c)A(x)`. -/
theorem theorem1_earnings (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {S : Set ℝ} (hS : FormatRule n k lam (xOpt n k lam a) (cOpt n k lam a) S) :
    Bench n k (Fstar n k lam a) = cOpt n k lam a * k + (1 - cOpt n k lam a) * W n k (xOpt n k lam a) ∧
    Rev (Mstar hk hkn hlam ha0 ha1 hS).toMechanism (Fstar n k lam a) =
      ((cOpt n k lam a * k + (1 - cOpt n k lam a) * A n k (xOpt n k lam a) : ℝ) : EReal) := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  exact ⟨Bench_erLaw H.hx H.hx1.le H.hc hkn.le H.ha, H.Rev_star hS ha0⟩

/-- At `λ=1` and `a ≤ a̲` the regret is `n a̲ D(a̲)`. -/
theorem Vopt_regret (hk : 1 ≤ k) (hkn : k < n) (h : a ≤ aLow n k 1) :
    Vopt n k 1 a = n * aLow n k 1 * D n k (aLow n k 1) := by
  obtain ⟨h1, -, h3⟩ := table_low hk hkn one_pos h
  have h4 := Theta_aLow hk hkn one_pos
  rw [Vopt, h1, h3, W]
  unfold Theta at h4
  linear_combination -(n * aLow n k 1) * h4

/-- The maximizer of the lower bound `Ψ` of Section 4.1 is the atom in the table, and it is unique. -/
theorem Psi_lt_Vopt (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hne : y ≠ xOpt n k lam a) :
    Psi n k lam a y < Vopt n k lam a := by
  obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam ha1
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hy1 : 0 < 1 - y := sub_pos.2 hy.2
  have hc0 : 0 ≤ max (a - y) 0 / (1 - y) := div_nonneg (le_max_right _ _) hy1.le
  have hc1 : max (a - y) 0 / (1 - y) < 1 := by
    rw [div_lt_one hy1]; exact max_lt (by linarith) hy1
  have ha' : a ≤ erU y (max (a - y) 0 / (1 - y)) := by rw [erU_floor hy.1 hy.2]; exact le_max_right _ _
  have hF := isLaw_erLaw hy.1 hy.2.le hc1 ha'
  obtain ⟨h1, h2⟩ := H.nature hS ha0 hF
  have h3 := psi_le_loss (thrAuction ha0 H hS).toMechanism hkn.le ha0 hy.1 hy.2.le hc0 hc1 ha' lam
  have h4 : loss lam (thrAuction ha0 H hS).toMechanism
      (erLaw y (max (a - y) 0 / (1 - y))) < ((Vopt n k lam a : ℝ) : EReal) := by
    refine lt_of_le_of_ne h1 fun h5 => hne ?_
    have h6 := h2 h5
    rw [← erLaw_atom hy.1 hy.2.le hc1, h6, erLaw_atom H.hx H.hx1.le H.hc]
  exact EReal.coe_lt_coe_iff.1 (h3.trans_lt h4)

/-! ### Sampling from `F⋆` -/

/-- One draws from `F⋆` by returning `c+(1-c)min{1,x/U}` for `U` uniform on `(0,1)`. -/
theorem sampling (hx : 0 < x) (hx1 : x ≤ 1) (hc : c < 1) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun U => c + (1 - c) * min 1 (x / U)) = erLaw x c := by
  have hm : Measurable fun U : ℝ => c + (1 - c) * min 1 (x / U) := by fun_prop
  haveI : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  haveI : IsProbabilityMeasure ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (fun U => c + (1 - c) * min 1 (x / U))) := Measure.isProbabilityMeasure_map hm.aemeasurable
  haveI : IsProbabilityMeasure (erLaw x c) := ⟨erLaw_univ hx hx1 hc⟩
  have h1c := sub_pos.2 hc
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun t => ?_)
  have key : tail ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (fun U => c + (1 - c) * min 1 (x / U))) t = tail (erLaw x c) t := by
    rw [tail_erLaw hx hx1 hc, tail, measureReal_def, Measure.map_apply hm measurableSet_Ioi,
      Measure.restrict_apply (hm measurableSet_Ioi)]
    split_ifs with h
    · set m := max t (erU x c)
      have hm0 : 0 < m - c := sub_pos.2 ((c_lt_erU hx hc).trans_le (le_max_right _ _))
      set y := (1 - c) * x / (m - c) with hy
      have hy0 : 0 < y := div_pos (mul_pos h1c hx) hm0
      have hy1 : y ≤ 1 := by
        rw [hy, div_le_one hm0]
        have : erU x c ≤ m := le_max_right _ _
        unfold erU at this; linarith
      have hset : volume ((fun U => c + (1 - c) * min 1 (x / U)) ⁻¹' Ioi t ∩ Set.Ioo 0 1) =
          volume (Set.Ioo 0 y) := by
        refine measure_congr ?_
        filter_upwards [Measure.ae_ne volume y] with U hU
        refine propext ⟨fun ⟨h1, h2⟩ => ⟨h2.1, ?_⟩, fun h2 => ⟨?_, h2.1, h2.2.trans_le hy1⟩⟩
        · have h1' : t < c + (1 - c) * min 1 (x / U) := h1
          rcases le_total t (erU x c) with h3 | h3
          · have : m = erU x c := max_eq_right h3
            have : y = 1 := by
              rw [hy, this]; exact qs_u hx hc
            rw [this]; exact h2.2
          · have h4 : m = t := max_eq_left h3
            have h5 : t < c + (1 - c) * (x / U) :=
              h1'.trans_le (by nlinarith [min_le_right 1 (x / U)])
            rw [hy, h4, lt_div_iff₀ (h4 ▸ hm0)]
            have h6 : U * (x / U) = x := mul_div_cancel₀ _ h2.1.ne'
            nlinarith [h2.1]
        · change t < c + (1 - c) * min 1 (x / U)
          have h3 : U * (m - c) < (1 - c) * x := (lt_div_iff₀ hm0).1 h2.2
          have h4 : m - c < (1 - c) * (x / U) := by
            rw [← mul_div_assoc, lt_div_iff₀ h2.1]; linarith
          have h5 : t ≤ m := le_max_left _ _
          rcases le_total 1 (x / U) with h6 | h6
          · rw [min_eq_left h6]; linarith
          · rw [min_eq_right h6]; linarith
      rw [hset]; simp [hy0.le]
    · have : (fun U => c + (1 - c) * min 1 (x / U)) ⁻¹' Ioi t ∩ Set.Ioo 0 1 = ∅ := by
        ext U; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨h1, -⟩
        nlinarith [min_le_left 1 (x / U), not_lt.1 h]
      rw [this]; simp
  rw [tail_eq_cdf, tail_eq_cdf] at key
  linarith

end RMUA
