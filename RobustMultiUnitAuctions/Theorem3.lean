import RobustMultiUnitAuctions.FixedReserve

/-!
# Theorem 3: the optimal fixed reserve
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam p q t s : ℝ}

/-- The class `𝓜_det` consists exactly of the auctions `Vick(s)` with `s∈[a,b]`. -/
theorem mem_detReserve_iff {M : Mechanism n k a b} : M ∈ detReserve n k a b ↔
    ∃ (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (s : ℝ) (hs : s ∈ Set.Icc a b),
      M = (vick n k ha hab hkn s hs).toMechanism := by
  constructor
  · rintro ⟨ha, hab, hkn, ⟨KV, KP, h1, h2⟩, hKP, ⟨s, hs, hKV⟩, rfl⟩
    refine ⟨ha, hab, hkn, s, hs, ?_⟩
    simp only at hKP hKV
    subst hKP hKV; rfl
  · rintro ⟨ha, hab, hkn, s, hs, rfl⟩
    exact ⟨ha, hab, hkn, fixedLottery s hs, rfl, ⟨s, hs, rfl⟩, rfl⟩

theorem mem_noReserve_iff {M : Mechanism n k a b} : M ∈ noReserve n k a b ↔
    ∃ (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n),
      M = (vick n k ha hab hkn a ⟨le_rfl, hab⟩).toMechanism := by
  constructor
  · rintro ⟨ha, hab, hkn, ⟨KV, KP, h1, h2⟩, hKP, hKV, rfl⟩
    refine ⟨ha, hab, hkn, ?_⟩
    simp only at hKP hKV
    subst hKP hKV; rfl
  · rintro ⟨ha, hab, hkn, rfl⟩
    exact ⟨ha, hab, hkn, fixedLottery a ⟨le_rfl, hab⟩, rfl, rfl, rfl⟩

theorem lotLoss_fixed (hs : s ∈ Set.Icc a b) (F : Measure ℝ) :
    lotLoss n k a b lam (fixedLottery s hs) F = lam * Bench n k F - RV n k b F s := by
  rw [lotLoss_reserve _ rfl]; simp [fixedLottery]

theorem loss_vick (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (hs : s ∈ Set.Icc a b) {F : Measure ℝ}
    (hF : IsLaw a b F) : loss lam (vick n k ha hab hkn s hs).toMechanism F =
      ((lam * Bench n k F - RV n k b F s : ℝ) : EReal) := by
  unfold vick; rw [loss_lottery ha hab hkn _ lam hF, lotLoss_fixed]

theorem IsLaw.mono {a' b' : ℝ} {F : Measure ℝ} (hF : IsLaw a b F) (h1 : a' ≤ a) (h2 : b ≤ b') :
    IsLaw a' b' F :=
  ⟨hF.prob, measure_mono_null (Set.compl_subset_compl.2 (Set.Icc_subset_Icc h1 h2)) hF.supp⟩

/-- If almost every tail value below `t` is one, then all values are at least `t`. -/
theorem wtail_eq_one_of_ae {F : Measure ℝ} [IsProbabilityMeasure F] (hat : a < t)
    (h : ∀ᵐ v ∂(volume.restrict (Set.Ioo a t)), tail F v = 1) : wtail F t = 1 := by
  have h1 : ∀ m : ℕ, ∃ v, t - 1 / ((m : ℝ) + 1) < v ∧ tail F v = 1 := by
    intro m
    by_contra hno
    push Not at hno
    have h2 : volume.restrict (Set.Ioo a t) {v | ¬ tail F v = 1} = 0 := h
    rw [Measure.restrict_apply' measurableSet_Ioo] at h2
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h3 : Set.Ioo (max a (t - 1 / ((m : ℝ) + 1))) t ⊆ {v | ¬ tail F v = 1} ∩ Set.Ioo a t := fun z hz =>
      ⟨hno z ((le_max_right _ _).trans_lt hz.1), (le_max_left _ _).trans_lt hz.1, hz.2⟩
    have h4 := measure_mono_null h3 h2
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h4
    exact absurd h4 (not_le.2 (max_lt hat (by linarith)))
  choose v hv1 hv2 using h1
  have h5 : ∀ᵐ x ∂F, ∀ m, v m < x := ae_all_iff.2 fun m => by
    have := (prob_compl_eq_zero_iff (μ := F) (s := Set.Ioi (v m)) measurableSet_Ioi).2 (by
      have := hv2 m; unfold tail at this
      rw [measureReal_def] at this
      rw [← ENNReal.toReal_eq_one_iff]; exact this)
    exact this
  have h6 : ∀ᵐ x ∂F, x ∈ Set.Ici t := by
    filter_upwards [h5] with x hx
    by_contra hcon
    have hlt : 0 < t - x := by simp only [Set.mem_Ici, not_le] at hcon; linarith
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hlt
    linarith [hv1 m, hx m]
  unfold wtail
  rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Ici).1 h6]; rfl

/-- The strict form of (C-1): no law attains `max_q φ(t,q)`. -/
theorem loss_fixed_lt (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ht : t ∈ Set.Ioc a 1)
    {F : Measure ℝ} (hF : IsLaw a 1 F) : lam * Bench n k F - RV n k 1 F t < JJ n k lam t := by
  haveI := hF.prob
  have ha1 : a ≤ 1 := ht.1.le.trans ht.2
  have ht0 : 0 < t := ha0.trans_lt ht.1
  have hn1 : 1 ≤ n := by omega
  have hz := wtail_mem F t
  have iA := fun x y => intervalIntegrable_comp_tail F (continuous_A (n := n) (k := k)) x y
  have iB := fun x y => intervalIntegrable_comp_tail F (continuous_B (n := n) (k := k) (lam := lam)) x y
  have iC := fun x y => intervalIntegrable_comp_tail F (continuous_C (n := n) (k := k)) x y
  have e1 := intervalIntegral.integral_add_adjacent_intervals (iA a t) (iA t 1)
  have e2 : ∫ v in t..1, B n k lam (tail F v) =
      lam * (∫ v in t..1, A n k (tail F v)) - ∫ v in t..1, C n k (tail F v) := by
    unfold B
    rw [intervalIntegral.integral_sub ((iA t 1).const_mul lam) (iC t 1), intervalIntegral.integral_const_mul]
  have hAle : ∀ v, A n k (tail F v) ≤ k := fun v => A_le (tail_nonneg F v) (tail_le_one F v)
  have c1 : ∫ v in a..t, A n k (tail F v) ≤ (t - a) * k := by
    have := intervalIntegral.integral_mono_on ht.1.le (iA a t) (intervalIntegrable_const (c := (k : ℝ)))
      fun v _ => hAle v
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have c1' : wtail F t ≠ 1 → ∫ v in a..t, A n k (tail F v) < (t - a) * k := by
    intro hne
    refine lt_of_le_of_ne c1 fun he => hne (wtail_eq_one_of_ae ht.1 ?_)
    have h2 : ∫ v in a..t, A n k (tail F v) = ∫ _v in a..t, (k : ℝ) := by
      rw [he, intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h2
    have h3 := (integral_eq_iff_of_ae_le ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).1 (iA a t))
      (integrable_const _) (Eventually.of_forall hAle)).1 h2
    filter_upwards [h3] with v hv
    by_contra hcon
    exact (A_lt hk hkn.le (tail_nonneg F v) (lt_of_le_of_ne (tail_le_one F v) hcon)).ne hv
  have hline : ∀ q ∈ Set.Icc (0 : ℝ) 1, (1 - t) * B n k lam q - t * A n k q ≤ JJ n k lam t - lam * k * t :=
    fun q hq => by have := fline_le_JJ (n := n) (k := k) (lam := lam) (t := t) hq; unfold fline at this; linarith
  have c2 : (∫ v in t..1, B n k lam (tail F v)) - t * A n k (wtail F t) ≤ JJ n k lam t - lam * k * t := by
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · have := hline _ hz
      rw [h1] at this ⊢
      simpa using this
    · have h2 : ∀ v ∈ Set.Icc t 1, (1 - t) * B n k lam (tail F v) ≤
          JJ n k lam t - lam * k * t + t * A n k (wtail F t) := fun v hv => by
        have h3 := hline _ (tail_mem F v)
        have h4 : A n k (tail F v) ≤ A n k (wtail F t) :=
          (A_strictMonoOn hk hn1).monotoneOn (tail_mem F v) hz
            ((tail_le_wtail F v).trans (wtail_antitone F hv.1))
        nlinarith [mul_le_mul_of_nonneg_left h4 ht0.le]
      have h3 := intervalIntegral.integral_mono_on h1.le ((iB t 1).const_mul (1 - t)) intervalIntegrable_const h2
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h3
      have := le_of_mul_le_mul_left h3 (sub_pos.2 h1)
      linarith
  have c2' : wtail F t = 1 →
      (∫ v in t..1, B n k lam (tail F v)) - t * A n k (wtail F t) < JJ n k lam t - lam * k * t := by
    intro h1
    have hp := pZero_spec hk hkn hlam
    refine lt_of_lt_of_le ?_ (hline _ ⟨hp.1.1.le, hp.1.2.le⟩)
    rw [h1, A_one hkn.le]
    have h2 := intervalIntegral.integral_mono_on ht.2 (iB t 1) intervalIntegrable_const
      fun v _ => B_le hk hkn hlam (tail_mem F v)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have := mul_lt_mul_of_pos_left (A_lt hk hkn.le hp.1.1.le hp.1.2) ht0
    linarith
  rw [Bench_eq hF ha1 hkn.le, ← e1]
  unfold RV
  by_cases hw : wtail F t = 1
  · nlinarith [c2' hw, mul_le_mul_of_nonneg_left c1 hlam.le]
  · nlinarith [c2, mul_lt_mul_of_pos_left (c1' hw) hlam]

/-- The loss when `q` is at one and the rest lies `ε` below the reserve. -/
theorem loss_fixed_near (hk : 1 ≤ k) (hkn : k < n) (ht : t ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    lam * Bench n k (gapLaw (t - ε) q 1) - RV n k 1 (gapLaw (t - ε) q 1) t =
      fline n k lam t q - lam * ε * (k - A n k q) := by
  have h1 : t - ε ≤ 1 := by linarith
  rw [Bench_gap h1 one_pos le_rfl hq.1 hq.2 hkn.le (by omega),
    RV_gap_low h1 one_pos le_rfl hq.1 hq.2 (by linarith) ht]
  unfold Wd fline B
  have := n_mul_L hkn.le (by omega) q (n := n) (k := k)
  rw [mul_one, sub_self, mul_zero, add_zero]
  linear_combination lam * (t - ε) * this

/-- `max_q φ(t,q)` is the worst-case loss of `Vick(t)` for every raised reserve. -/
theorem worstLoss_vick (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ht : t ∈ Set.Ioc a 1) :
    worstLoss lam (vick n k ha0 ha1 hkn.le t ⟨ht.1.le, ht.2⟩).toMechanism = ((JJ n k lam t : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun F hF => ?_) ?_
  · rw [loss_vick ha0 ha1 hkn.le _ hF, EReal.coe_le_coe_iff]; exact (loss_fixed_lt hk hkn hlam ha0 ht hF).le
  set S := worstLoss lam (vick n k ha0 ha1 hkn.le t ⟨ht.1.le, ht.2⟩).toMechanism
  have h1 : ∀ q ∈ Set.Ioc (0 : ℝ) 1, ((fline n k lam t q : ℝ) : EReal) ≤ S := by
    intro q hq
    have hlim : Tendsto (fun ε => ((fline n k lam t q - lam * ε * (k - A n k q) : ℝ) : EReal)) (𝓝[>] 0)
        (𝓝 ((fline n k lam t q : ℝ) : EReal)) := by
      have : Continuous fun ε : ℝ => ((fline n k lam t q - lam * ε * (k - A n k q) : ℝ) : EReal) :=
        continuous_coe_real_ereal.comp (by fun_prop)
      have h2 := this.tendsto 0
      simp only [mul_zero, zero_mul, sub_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 ht.1)] with ε hε
    have hF : IsLaw a 1 (gapLaw (t - ε) q 1) :=
      (isLaw_gap (by linarith [ht.2, hε.1]) one_pos le_rfl hq.1 hq.2).mono (by linarith [hε.2]) le_rfl
    rw [← loss_fixed_near hk hkn ht.2 hε.1 hq, ← loss_vick ha0 ha1 hkn.le _ hF]
    exact le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam _ F) _ hF
  obtain ⟨q, hq, he⟩ := JJ_attained (n := n) (k := k) (lam := lam) (t := t)
  rw [he]
  rcases eq_or_lt_of_le hq.1 with h0 | h0
  · have hlim : Tendsto (fun q => ((fline n k lam t q : ℝ) : EReal)) (𝓝[>] 0)
        (𝓝 ((fline n k lam t 0 : ℝ) : EReal)) := by
      have : Continuous fun q : ℝ => ((fline n k lam t q : ℝ) : EReal) :=
        continuous_coe_real_ereal.comp (continuous_const.add fline_continuous)
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [← h0]
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with q hq using h1 q ⟨hq.1, hq.2.le⟩
  · exact h1 q ⟨h0, hq.2⟩

theorem worstLoss_floor (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    worstLoss lam (vick n k ha0 ha1.le hkn.le a ⟨le_rfl, ha1.le⟩).toMechanism = ((Va n k lam a : ℝ) : EReal) := by
  have hp := pZero_spec hk hkn hlam
  have hG := isLaw_gap ha1.le one_pos le_rfl hp.1.1 hp.1.2.le
  refine le_antisymm (iSup₂_le fun F hF => ?_) ?_
  · unfold vick
    rw [loss_lottery ha0 _ hkn.le _ lam hF, EReal.coe_le_coe_iff]
    exact (noReserve_worst hk hkn hlam ha1 rfl rfl hF).1
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam _ F) _ hG)
    unfold vick
    rw [loss_lottery ha0 _ hkn.le _ lam hG, EReal.coe_eq_coe_iff]
    exact ((noReserve_worst hk hkn hlam ha1 rfl rfl hG).2.2 rfl).symm

/-- The no-reserve value (12), with its unique worst law. -/
theorem noReserve_value (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    value lam (noReserve n k a 1) = ((Va n k lam a : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun M hM => ?_)
  · rw [← worstLoss_floor hk hkn hlam ha0 ha1]
    exact iInf₂_le _ (mem_noReserve_iff.2 ⟨ha0, ha1.le, hkn.le, rfl⟩)
  · obtain ⟨_, _, _, rfl⟩ := mem_noReserve_iff.1 hM
    rw [worstLoss_floor hk hkn hlam ha0 ha1]

theorem value_mono {𝓒 𝓒' : Set (Mechanism n k a b)} (h : 𝓒 ⊆ 𝓒') : value lam 𝓒' ≤ value lam 𝓒 :=
  le_iInf₂ fun M hM => iInf₂_le M (h hM)

section main
variable (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
include hk hkn hlam ha0 ha1

theorem det_lower {M : Mechanism n k a 1} (hM : M ∈ detReserve n k a 1) :
    ((min (Vf n k lam) (Va n k lam a) : ℝ) : EReal) ≤ worstLoss lam M := by
  obtain ⟨_, _, _, s, hs, rfl⟩ := mem_detReserve_iff.1 hM
  rcases eq_or_lt_of_le hs.1 with h1 | h1
  · subst h1; rw [worstLoss_floor hk hkn hlam ha0 ha1, EReal.coe_le_coe_iff]; exact min_le_right _ _
  · rw [worstLoss_vick hk hkn hlam ha0 ha1.le ⟨h1, hs.2⟩, EReal.coe_le_coe_iff]
    exact (min_le_left _ _).trans (JJ_ge hk hkn hlam s)

theorem det_value : value lam (detReserve n k a 1) = ((min (Vf n k lam) (Va n k lam a) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun M hM => det_lower hk hkn hlam ha0 ha1 hM)
  have ht := tf_mem hk hkn hlam
  rcases le_total (Vf n k lam) (Va n k lam a) with h1 | h1
  · rw [min_eq_left h1]
    have h2 := ((Vf_le_Va_iff hk hkn hlam).1 h1).trans_lt (aF_lt_tf hk hkn hlam)
    refine (iInf₂_le (vick n k ha0 ha1.le hkn.le (tf n k lam) ⟨h2.le, ht.2.le⟩).toMechanism
      (mem_detReserve_iff.2 ⟨_, _, _, _, _, rfl⟩)).trans ?_
    rw [worstLoss_vick hk hkn hlam ha0 ha1.le ⟨h2, ht.2.le⟩, JJ_tf hk hkn hlam]
  · rw [min_eq_right h1]
    refine (iInf₂_le (vick n k ha0 ha1.le hkn.le a ⟨le_rfl, ha1.le⟩).toMechanism
      (mem_detReserve_iff.2 ⟨_, _, _, _, _, rfl⟩)).trans ?_
    rw [worstLoss_floor hk hkn hlam ha0 ha1]

/-- Which fixed reserves are optimal. -/
theorem det_optimal_iff (hs : s ∈ Set.Icc a 1) :
    IsOptimal lam (detReserve n k a 1) (vick n k ha0 ha1.le hkn.le s hs).toMechanism ↔
      (s = a ∧ aF n k lam ≤ a) ∨ (s = tf n k lam ∧ a ≤ aF n k lam) := by
  have hm : (vick n k ha0 ha1.le hkn.le s hs).toMechanism ∈ detReserve n k a 1 :=
    mem_detReserve_iff.2 ⟨_, _, _, _, _, rfl⟩
  have hat := aF_lt_tf hk hkn hlam
  unfold IsOptimal
  rw [det_value hk hkn hlam ha0 ha1]
  rcases eq_or_lt_of_le hs.1 with h1 | h1
  · subst h1
    rw [worstLoss_floor hk hkn hlam ha0 ha1, EReal.coe_eq_coe_iff, eq_comm, min_eq_right_iff,
      Va_le_Vf_iff hk hkn hlam]
    constructor
    · exact fun h => Or.inl ⟨rfl, h.2⟩
    · rintro (h | h)
      · exact ⟨hm, h.2⟩
      · exact absurd (h.1 ▸ h.2) (not_le.2 hat)
  · rw [worstLoss_vick hk hkn hlam ha0 ha1.le ⟨h1, hs.2⟩, EReal.coe_eq_coe_iff]
    constructor
    · rintro ⟨-, h⟩
      have h2 : s = tf n k lam := by
        by_contra hne
        exact absurd (h ▸ JJ_gt hk hkn hlam hne) (not_lt.2 (min_le_left _ _))
      rw [h2, JJ_tf hk hkn hlam, eq_comm, min_eq_left_iff, Vf_le_Va_iff hk hkn hlam] at h
      exact Or.inr ⟨h2, h⟩
    · rintro (h | h)
      · exact absurd h.1 h1.ne'
      · refine ⟨hm, ?_⟩
        rw [h.1, JJ_tf hk hkn hlam, min_eq_left ((Vf_le_Va_iff hk hkn hlam).2 h.2)]

/-- A raised fixed reserve is never optimal among random reserves, and the floor is optimal exactly for
`a≥a₀`. -/
theorem fixed_not_optimal (hs : s ∈ Set.Icc a 1)
    (hopt : IsOptimal lam (randReserve n k a 1) (vick n k ha0 ha1.le hkn.le s hs).toMechanism) :
    s = a ∧ aZero n k lam ≤ a := by
  obtain ⟨hF, ⟨ℓ, hKP, hcdf, -, -, -, -, -, huniq⟩, hval⟩ := theorem4 (n := n) hk hkn hlam ha0 ha1
  have hKV := huniq (fixedLottery s hs) rfl hopt
  have hsd : s = a := by
    by_contra hne
    have h1 : a < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
    -- the saddle law would attain the worst loss of `Vick(s)`
    have h2 : IsOptimal lam (randReserve n k a 1) (vick n k ha0 ha1.le hkn.le s hs).toMechanism := hopt
    have h3 := h2.2
    rw [worstLoss_vick hk hkn hlam ha0 ha1.le ⟨h1, hs.2⟩, hval, EReal.coe_eq_coe_iff] at h3
    have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
    have h4 := loss_fixed_lt hk hkn hlam ha0 ⟨h1, hs.2⟩ H.isLaw
    have h5 : IsLaw a 1 (FR n k lam a) := hF
    haveI := H.isLaw.prob
    have h6 := (reserve_le (n := n) (k := k) (lam := lam) (fixedLottery s hs) rfl
      fun t ht => RV_gap_le H.has H.hs0 H.hs1 H.hp0 H.hp1 H.hk H.hkn H.floor (t := t) ht).1
    rw [lotLoss_fixed, Bench_gap H.has H.hs0 H.hs1 H.hp0 H.hp1 hkn.le (by omega : 1 ≤ n)] at h6
    rw [Bench_gap H.has H.hs0 H.hs1 H.hp0 H.hp1 hkn.le (by omega : 1 ≤ n)] at h4
    rw [VR_eq hk hkn hlam ha0 ha1] at h3
    linarith
  refine ⟨hsd, ?_⟩
  by_contra hcon
  push Not at hcon
  subst hsd
  have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
  have h1 := hcdf s ⟨le_rfl, ha1.le⟩
  have h2 : ℓ.cdf s = 1 := by
    unfold Lottery.cdf; rw [hKP, add_zero, ← hKV]
    change (Measure.dirac s).real _ = 1
    simp [measureReal_def]
  rw [h2] at h1
  have hp0 := pZero_spec hk hkn hlam
  rcases le_or_gt s (aLow n k lam) with h3 | h3
  · rw [pR_low h3, sR_low h3] at h1
    have h4 := (aLow_spec hk hkn hlam).1
    unfold Kcdf at h1
    split_ifs at h1 with h5
    · unfold h at h1; rw [D_one hkn] at h1; simp at h1
    · have h6 : s = aLow n k lam := le_antisymm h3 (not_lt.1 h5)
      rw [← h6, one_mul, div_self (h6 ▸ h4.1).ne', Hcap_of_ge le_rfl] at h1
      unfold h at h1; rw [D_one hkn] at h1; simp at h1
  · have hp := pR_mid hk hkn hlam ⟨h3, hcon⟩
    have has := (H.gap hp.1.2).1
    unfold Kcdf at h1
    rw [if_pos has] at h1
    have h4 := h_strictMonoOn hk hkn ⟨hp0.1.1.le, hp0.1.2⟩ ⟨H.hp0.le, hp.1.2⟩ hp.1.1
    rw [hp0.2] at h4
    rw [eq_div_iff (hlam.trans h4).ne', one_mul] at h1
    exact h4.ne' h1

/-- Randomizing the reserve strictly improves on the best fixed price exactly when `a<a₀`. -/
theorem randomize_iff : value lam (randReserve n k a 1) < value lam (detReserve n k a 1) ↔
    a < aZero n k lam := by
  have hle := value_mono (lam := lam) (detReserve_subset (n := n) (k := k) (a := a) (b := 1))
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    refine absurd h (not_lt.2 ?_)
    rw [(theorem4 hk hkn hlam ha0 ha1).2.2, VR_high hk hkn hlam ha0 ha1 hcon, det_value hk hkn hlam ha0 ha1,
      EReal.coe_le_coe_iff]
    exact min_le_right _ _
  · intro h
    refine lt_of_le_of_ne hle fun he => ?_
    have key : ∀ s (hs : s ∈ Set.Icc a 1),
        IsOptimal lam (detReserve n k a 1) (vick n k ha0 ha1.le hkn.le s hs).toMechanism → False :=
      fun s hs ho => absurd (fixed_not_optimal hk hkn hlam ha0 ha1 hs
        ⟨detReserve_subset ho.1, ho.2.trans he.symm⟩).2 (not_le.2 h)
    rcases le_total a (aF n k lam) with h1 | h1
    · have h2 := h1.trans_lt (aF_lt_tf hk hkn hlam)
      exact key (tf n k lam) ⟨h2.le, (tf_mem hk hkn hlam).2.le⟩
        ((det_optimal_iff hk hkn hlam ha0 ha1 _).2 (Or.inr ⟨rfl, h1⟩))
    · exact key a ⟨le_rfl, ha1.le⟩ ((det_optimal_iff hk hkn hlam ha0 ha1 _).2 (Or.inl ⟨rfl, h1⟩))

end main

theorem aF_lt_aZero (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) : aF n k lam < aZero n k lam := by
  by_contra hcon
  push Not at hcon
  have h1 := (tf_mem hk hkn hlam).2
  have h2 := aF_lt_tf hk hkn hlam
  have ha0 := (aF_pos hk hkn hlam).le
  have ha1 := h2.trans h1
  -- at `a=a_f` both `a_f` and `t_f` are optimal fixed reserves, and no reserve is optimal in `𝓜_rand`
  have h3 := (det_optimal_iff hk hkn hlam ha0 ha1 (s := tf n k lam) ⟨h2.le, h1.le⟩).2 (Or.inr ⟨rfl, le_rfl⟩)
  have h4 : ¬ (value lam (randReserve n k (aF n k lam) 1) < value lam (detReserve n k (aF n k lam) 1)) :=
    fun h => absurd ((randomize_iff hk hkn hlam ha0 ha1).1 h) (not_lt.2 hcon)
  have h5 := le_antisymm (value_mono (lam := lam) detReserve_subset) (not_lt.1 h4)
  have h6 := fixed_not_optimal hk hkn hlam ha0 ha1 ⟨h2.le, h1.le⟩ ⟨detReserve_subset h3.1, h3.2.trans h5.symm⟩
  exact h2.ne' h6.1

/-- **Theorem 3 (optimal fixed reserve) with Proposition C-1.** -/
theorem theorem3 (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    (∃! q, q ∈ Set.Ioo 0 (pZero n k lam) ∧ zeta n k q = lam) ∧
    (qf n k lam ∈ Set.Ioo 0 (pZero n k lam) ∧ zeta n k (qf n k lam) = lam) ∧
    0 < aF n k lam ∧ aF n k lam < min (tf n k lam) (aZero n k lam) ∧ tf n k lam < 1 ∧
    ∀ (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1),
      value lam (detReserve n k a 1) = ((min (Vf n k lam) (Va n k lam a) : ℝ) : EReal) ∧
      -- the optimal prices
      (∀ (s : ℝ) (hs : s ∈ Set.Icc a 1),
        (a < aF n k lam → (IsOptimal lam (detReserve n k a 1) (vick n k ha0 ha1.le hkn.le s hs).toMechanism ↔
          s = tf n k lam)) ∧
        (aF n k lam < a → (IsOptimal lam (detReserve n k a 1) (vick n k ha0 ha1.le hkn.le s hs).toMechanism ↔
          s = a)) ∧
        (a = aF n k lam → (IsOptimal lam (detReserve n k a 1) (vick n k ha0 ha1.le hkn.le s hs).toMechanism ↔
          (s = a ∨ s = tf n k lam)))) ∧
      -- the supremum at `t_f` is approached and not attained
      (∀ ht : a < tf n k lam,
        let M := (vick n k ha0 ha1.le hkn.le (tf n k lam) ⟨ht.le, (tf_mem hk hkn hlam).2.le⟩).toMechanism
        worstLoss lam M = ((Vf n k lam : ℝ) : EReal) ∧
        (∀ F ∈ Laws a 1, loss lam M F < ((Vf n k lam : ℝ) : EReal)) ∧
        (∀ ε ∈ Set.Ioo 0 (tf n k lam - a), IsLaw a 1 (gapLaw (tf n k lam - ε) (qf n k lam) 1)) ∧
        Tendsto (fun ε => loss lam M (gapLaw (tf n k lam - ε) (qf n k lam) 1)) (𝓝[>] 0)
          (𝓝 ((Vf n k lam : ℝ) : EReal))) ∧
      -- randomization
      (value lam (randReserve n k a 1) < value lam (detReserve n k a 1) ↔ a < aZero n k lam) := by
  have hat := aF_lt_tf hk hkn hlam
  have htf := tf_mem hk hkn hlam
  refine ⟨existsUnique_qf hk hkn hlam, qf_spec hk hkn hlam, aF_pos hk hkn hlam,
    lt_min hat (aF_lt_aZero hk hkn hlam), htf.2, fun a ha0 ha1 =>
    ⟨det_value hk hkn hlam ha0 ha1, fun s hs => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun ht => ?_,
      randomize_iff hk hkn hlam ha0 ha1⟩⟩
  · rw [det_optimal_iff hk hkn hlam ha0 ha1 hs]
    exact ⟨fun h1 => h1.elim (fun h2 => absurd h2.2 (not_le.2 h)) fun h2 => h2.1, fun h1 => Or.inr ⟨h1, h.le⟩⟩
  · rw [det_optimal_iff hk hkn hlam ha0 ha1 hs]
    exact ⟨fun h1 => h1.elim (fun h2 => h2.1) fun h2 => absurd h2.2 (not_le.2 h), fun h1 => Or.inl ⟨h1, h.le⟩⟩
  · rw [det_optimal_iff hk hkn hlam ha0 ha1 hs]
    exact ⟨fun h1 => h1.elim (fun h2 => Or.inl h2.1) fun h2 => Or.inr h2.1,
      fun h1 => h1.elim (fun h2 => Or.inl ⟨h2, h.ge⟩) fun h2 => Or.inr ⟨h2, h.le⟩⟩
  · intro M
    have hq := qf_spec hk hkn hlam
    have hq1 := hq.1.2.trans (pZero_spec hk hkn hlam).1.2
    have hlaw : ∀ ε ∈ Set.Ioo 0 (tf n k lam - a), IsLaw a 1 (gapLaw (tf n k lam - ε) (qf n k lam) 1) :=
      fun ε hε => (isLaw_gap (by linarith [htf.2, hε.1]) one_pos le_rfl hq.1.1 hq1.le).mono
        (by linarith [hε.2]) le_rfl
    refine ⟨by rw [← JJ_tf hk hkn hlam]; exact worstLoss_vick hk hkn hlam ha0 ha1.le ⟨ht, htf.2.le⟩,
      fun F hF => ?_, hlaw, ?_⟩
    · rw [loss_vick ha0 ha1.le hkn.le _ hF, EReal.coe_lt_coe_iff, ← JJ_tf hk hkn hlam]
      exact loss_fixed_lt hk hkn hlam ha0 ⟨ht, htf.2.le⟩ hF
    · have h1 : Tendsto (fun ε : ℝ => ((fline n k lam (tf n k lam) (qf n k lam) -
          lam * ε * (k - A n k (qf n k lam)) : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ((Vf n k lam : ℝ) : EReal)) := by
        have : Continuous fun ε : ℝ => ((fline n k lam (tf n k lam) (qf n k lam) -
          lam * ε * (k - A n k (qf n k lam)) : ℝ) : EReal) := continuous_coe_real_ereal.comp (by fun_prop)
        have h2 := this.tendsto 0
        simp only [mul_zero, zero_mul, sub_zero, fline_qf hk hkn hlam] at h2
        simp only [fline_qf hk hkn hlam]
        exact h2.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 ht)] with ε hε
      rw [loss_vick ha0 ha1.le hkn.le _ (hlaw ε hε), loss_fixed_near hk hkn htf.2.le hε.1 ⟨hq.1.1, hq1.le⟩]

end RMUA
