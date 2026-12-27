import RobustMultiUnitAuctions.Odds

/-!
# Proposition 6: Vickrey and standard ratios
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam α q x p s : ℝ}

/-- A fixed reserve strictly above the floor earns zero at the point mass at the floor, so its ratio is
zero. -/
theorem fixed_ratio_zero (ha0 : 0 < a) (ha1 : a ≤ 1) (hk : 1 ≤ k) (hkn : k ≤ n) (hs : s ∈ Set.Ioc a 1) :
    let M := (vick n k ha0.le ha1 hkn s ⟨hs.1.le, hs.2⟩).toMechanism
    Rev M (Measure.dirac a) = 0 ∧ worstRatio M = 0 := by
  intro M
  have hF : IsLaw a 1 (Measure.dirac a) := isLaw_dirac ⟨le_rfl, ha1⟩
  have h1 : Rev M (Measure.dirac a) = 0 := by
    haveI := hF.prob
    rw [Rev_vick ha0.le ha1 hkn _ hF, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    have e1 : wtail (Measure.dirac a) s = 0 := by
      unfold wtail; rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
      simp [hs.1]
    have e2 : ∀ t ∈ uIcc s 1, C n k (tail (Measure.dirac a) t) = 0 := fun t ht => by
      rw [uIcc_of_le hs.2] at ht
      have : tail (Measure.dirac a) t = 0 := by
        unfold tail; rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
        simp [(hs.1.trans_le ht.1).le]
      rw [this, C_zero]
    rw [e1, A_zero, intervalIntegral.integral_congr e2]; simp
  have hp := Bench_pos (n := n) (k := k) ha0 hk hkn hF
  refine ⟨h1, le_antisymm ?_ (le_iInf₂ fun F hF' => ?_)⟩
  · refine (iInf₂_le (f := fun F _ => Rev M F / ((Bench n k F : ℝ) : EReal)) _ ⟨hF, hp⟩).trans ?_
    rw [h1]; simp
  · haveI := hF'.1.prob
    rw [Rev_vick ha0.le ha1 hkn _ hF'.1]
    refine EReal.div_nonneg ?_ (EReal.coe_nonneg.2 hF'.2.le)
    rw [EReal.coe_nonneg]
    refine add_nonneg (mul_nonneg (ha0.trans hs.1).le (A_nonneg (wtail_mem F s).1 (wtail_mem F s).2))
      (intervalIntegral.integral_nonneg hs.2 fun t _ => C_nonneg (tail_mem F t).1 (tail_mem F t).2)

section
variable (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 < a) (ha1 : a < 1)
include hk hkn ha0 ha1

/-- The no-reserve ratio: the zero of (E-4). -/
theorem ratio_floor : ∃ α ∈ Set.Ioo (0 : ℝ) 1,
    ratio (noReserve n k a 1) = ((α : ℝ) : EReal) ∧ ratio (detReserve n k a 1) = ((α : ℝ) : EReal) ∧
    a = aOf n k α ∧ Va n k α a = 0 ∧ value α (noReserve n k a 1) = 0 ∧
    value α (detReserve n k a 1) = 0 ∧
    (k * a * (1 - α) = (1 - a) * (α * A n k (pZero n k α) - C n k (pZero n k α)) ∧
      h n k (pZero n k α) = α) ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, k * a * (1 - β) = (1 - a) * (β * A n k (pZero n k β) - C n k (pZero n k β)) →
      β = α := by
  obtain ⟨α, hα, hz, hr, hu⟩ := ratio_zero (𝓒 := noReserve n k a 1) ha0 ha1.le hk hkn.le
    subset_rfl (value_one_pos hk hkn ha0.le ha1)
  have hV : Va n k α a = 0 := by
    have := hz; rwa [noReserve_value hk hkn hα.1 ha0.le ha1, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at this
  have hdet : value α (detReserve n k a 1) = 0 := by
    have hq := qf_spec hk hkn hα.1
    have hVf : 0 ≤ Vf n k α := by
      rw [Vf_eq_B hk hkn hα.1]
      have := B_strictMono hk hkn hα.1 ⟨le_rfl, (hq.1.1.trans hq.1.2).le⟩ ⟨hq.1.1.le, hq.1.2.le⟩ hq.1.1
      rw [B_zero] at this; exact this.le
    rw [det_value hk hkn hα.1 ha0.le ha1, hV, min_eq_right hVf]; rfl
  refine ⟨α, hα, hr, ratio_eq_of_zero ha0 hk hkn.le _ hdet, (Va_eq_zero_iff hk hkn hα.1).1 hV, hV, hz, hdet,
    ⟨?_, (pZero_spec hk hkn hα.1).2⟩, fun β hβ h => hu β ?_⟩
  · unfold Va B at hV; linarith
  · rw [noReserve_value hk hkn hβ.1 ha0.le ha1, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    unfold Va B; linarith

/-- The no-reserve auction and the two-point law at the zero solve the ratio problem. -/
theorem ratio_floor_saddle (hα : 0 < α) (h : value α (noReserve n k a 1) = 0) :
    let M := (vick n k ha0.le ha1.le hkn.le a ⟨le_rfl, ha1.le⟩).toMechanism
    let F := gapLaw a (pZero n k α) 1
    worstRatio M = ratio (noReserve n k a 1) ∧ IsLaw a 1 F ∧
      Rev M F / ((Bench n k F : ℝ) : EReal) = ((α : ℝ) : EReal) ∧
      ∀ F' ∈ Laws a 1, ((α : ℝ) : EReal) ≤ Rev M F' / ((Bench n k F' : ℝ) : EReal) := by
  intro M F
  have hp := pZero_spec hk hkn hα
  have hG : IsLaw a 1 F := isLaw_gap ha1.le one_pos le_rfl hp.1.1 hp.1.2.le
  have hM : M ∈ noReserve n k a 1 := mem_noReserve_iff.2 ⟨ha0.le, ha1.le, hkn.le, rfl⟩
  have hV : Va n k α a = 0 := by
    rwa [noReserve_value hk hkn hα ha0.le ha1, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
  have h1 : ∀ F' ∈ Laws a 1, loss α M F' ≤ 0 := fun F' hF' => by
    refine (le_iSup₂ (f := fun F' (_ : F' ∈ Laws a 1) => loss α M F') F' hF').trans ?_
    change worstLoss α M ≤ 0
    rw [worstLoss_floor hk hkn hα ha0.le ha1, hV]; rfl
  have h2 : loss α M F = 0 := by
    unfold M vick
    rw [loss_lottery ha0.le _ hkn.le _ α hG, ← EReal.coe_zero, ← hV, EReal.coe_eq_coe_iff]
    exact (noReserve_worst hk hkn hα ha1 rfl rfl hG).2.2 rfl
  have hs := ratio_saddle ha0 hk hkn.le (noReserve n k a 1) hG h1 (fun M' hM' => ?_) hM
  · exact ⟨(ratio_optimal_iff ha0 hk hkn.le _ h hM).2
      ⟨hM, by rw [worstLoss_floor hk hkn hα ha0.le ha1, hV, h]; rfl⟩, hG, hs.1, hs.2.1⟩
  · obtain ⟨_, _, _, rfl⟩ := mem_noReserve_iff.1 hM'
    exact h2.ge

/-- For a random reserve the ratio is the zero of Theorem 4; the auction and law of Theorem 4 at that
weight also solve the ratio problem. -/
theorem ratio_rand : ∃ α ∈ Set.Ioo (0 : ℝ) 1, ratio (randReserve n k a 1) = ((α : ℝ) : EReal) ∧
    value α (randReserve n k a 1) = 0 ∧ VR n k α a = 0 ∧ aLow n k α < a ∧
    ∃ ℓ : Lottery a 1, ℓ.KP = 0 ∧ (∀ t ∈ Set.Icc a 1, ℓ.cdf t = Kcdf n k α (pR n k α a) (sR n k α a) t) ∧
      let M := (lotteryAuction ha0.le ha1.le hkn.le ℓ).toMechanism
      let F := FR n k α a
      IsLaw a 1 F ∧ worstRatio M = ratio (randReserve n k a 1) ∧
      Rev M F / ((Bench n k F : ℝ) : EReal) = ((α : ℝ) : EReal) ∧
      (∀ F' ∈ Laws a 1, ((α : ℝ) : EReal) ≤ Rev M F' / ((Bench n k F' : ℝ) : EReal)) ∧
      ∀ M' ∈ randReserve n k a 1, Rev M' F / ((Bench n k F : ℝ) : EReal) ≤ ((α : ℝ) : EReal) := by
  obtain ⟨α, hα, hz, hr, -⟩ := ratio_zero (𝓒 := randReserve n k a 1) ha0 ha1.le hk hkn.le
    (noReserve_subset.trans detReserve_subset) (value_one_pos hk hkn ha0.le ha1)
  obtain ⟨hF, ⟨ℓ, l1, l2, l3, l4, l5, l6, -, -⟩, hv⟩ := theorem4 (n := n) hk hkn hα.1 ha0.le ha1
  have hV : VR n k α a = 0 := by
    have := hz; rwa [hv, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at this
  have hrc : aLow n k α < a := by
    by_contra h
    push Not at h
    have := Vopt_low_pos hk hkn hα.1 h
    rw [← VR_low hk hkn hα.1 ha0.le ha1 h, hV] at this; exact lt_irrefl _ this
  have h0 : ((VR n k α a : ℝ) : EReal) = 0 := by rw [hV]; rfl
  rw [h0] at l5
  rw [l5] at l4 l6
  have hs := ratio_saddle ha0 hk hkn.le (randReserve n k a 1) hF l4 l6 l3.1
  exact ⟨α, hα, hr, hz, hV, hrc, ℓ, l1, l2, hF, (ratio_optimal_iff ha0 hk hkn.le _ hz l3.1).2 l3, hs⟩

end

/-- **Proposition 6 (when no reserve is best).** -/
theorem proposition6 (hk : 1 ≤ k) (hkn : k < n) : ∃ τ₀ τₛ : ℝ, 0 < τ₀ ∧ τ₀ ≤ τₛ ∧ τₛ < 1 ∧
    (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ratio (noReserve n k a 1) = ((α : ℝ) : EReal) ∧
      ratio (detReserve n k a 1) = ratio (noReserve n k a 1) ∧
      (a = aZero n k α ↔ a = τ₀) ∧ (a = aS n k α ↔ a = τₛ) ∧
      (ratio (randReserve n k a 1) = ratio (noReserve n k a 1) ↔ τ₀ ≤ a) ∧
      (ratio (standard n k a 1) = ratio (noReserve n k a 1) ↔ τₛ ≤ a)) ∧
    (k = 1 → τ₀ = τₛ ∧ ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ratio (standard n k a 1) = ratio (randReserve n k a 1)) ∧
    (1 < k → τ₀ < τₛ ∧ ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (ratio (randReserve n k a 1) < ratio (standard n k a 1) ↔ a < τₛ)) := by
  obtain ⟨m0, hm0, H0⟩ := crossing_aZero (n := n) hk hkn
  obtain ⟨ms, hms, HS⟩ := crossing_aS (n := n) hk hkn
  have hmono := aOf_strictMono (n := n) hk hkn
  have hle : m0 ≤ ms := (H0 ms hms).1.1 ((aS_order (n := n) hk hkn hms.1).1.trans ((HS ms hms).1.2 le_rfl))
  -- the comparison with the floor at the no-reserve zero
  have key : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ratio (noReserve n k a 1) = ((α : ℝ) : EReal) ∧
      ratio (detReserve n k a 1) = ratio (noReserve n k a 1) ∧
      (a = aZero n k α ↔ a = aOf n k m0) ∧ (a = aS n k α ↔ a = aOf n k ms) ∧
      (ratio (randReserve n k a 1) = ratio (noReserve n k a 1) ↔ aOf n k m0 ≤ a) ∧
      (ratio (standard n k a 1) = ratio (noReserve n k a 1) ↔ aOf n k ms ≤ a) := by
    rintro a ⟨ha0, ha1⟩
    obtain ⟨α, hα, r1, r2, hdA, hV, z1, z2, -, -⟩ := ratio_floor hk hkn ha0 ha1
    have c0 := H0 α hα
    have cs := HS α hα
    rw [← hdA] at c0 cs
    have e0 : m0 ≤ α ↔ aOf n k m0 ≤ a := by
      conv_rhs => rw [hdA]
      exact (hmono.le_iff_le hm0 hα).symm
    have es : ms ≤ α ↔ aOf n k ms ≤ a := by
      conv_rhs => rw [hdA]
      exact (hmono.le_iff_le hms hα).symm
    have f0 : α = m0 ↔ a = aOf n k m0 := by
      conv_rhs => rw [hdA]
      exact (hmono.injOn.eq_iff hα hm0).symm
    have fs : α = ms ↔ a = aOf n k ms := by
      conv_rhs => rw [hdA]
      exact (hmono.injOn.eq_iff hα hms).symm
    have hrc : aLow n k α < a := by
      by_contra h
      have h1 := Vopt_low_pos hk hkn hα.1 (not_lt.1 h)
      have h2 := value_mono (lam := α) (subset_univ (noReserve n k a 1))
      rw [z1, value_univ hk hkn hα.1 ha0.le ha1, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h2
      linarith
    have n1 : noReserve n k a 1 ⊆ randReserve n k a 1 := noReserve_subset.trans detReserve_subset
    have t3 := (ratio_sign ha0 ha1.le hk hkn.le n1 α).2.1
    have ts := (ratio_sign ha0 ha1.le hk hkn.le (n1.trans (randReserve_subset hk)) α).2.1
    have v3 := (theorem4 (n := n) hk hkn hα.1 ha0.le ha1).2.2
    have hz3 : value α (randReserve n k a 1) = 0 ↔ aZero n k α ≤ a := by
      constructor
      · intro h
        by_contra hc
        have := (randomize_iff hk hkn hα.1 ha0.le ha1).2 (not_le.1 hc)
        rw [z2, h] at this; exact lt_irrefl _ this
      · intro h; rw [v3, VR_high hk hkn hα.1 ha0.le ha1 h, hV]; rfl
    refine ⟨α, hα, r1, r2.trans r1.symm, by rw [← f0, ← c0.2, eq_comm], by rw [← fs, ← cs.2, eq_comm], ?_, ?_⟩
    · rw [r1, t3, hz3, c0.1, e0]
    · rw [r1, ts, ← es, ← cs.1]
      constructor
      · intro h
        by_contra hc
        push Not at hc
        rcases eq_or_lt_of_le hk with hk1 | hk1
        · rw [std_single hk hkn hα.1 ha0.le ha1 hk1.symm, hz3, (aS_order hk hkn hα.1).2.2.2 hk1.symm] at h
          linarith
        · have h1 := std_lt_rand hk hkn hα.1 ha0.le ha1 hk1 hrc hc
          have h2 := value_mono (lam := α) n1
          rw [z1] at h2
          rw [h] at h1; exact absurd h1 (not_lt.2 h2)
      · intro h
        have := std_eq_high hk hkn hα.1 ha0.le ha1 h
        rw [this.1, this.2, hV]; rfl
  refine ⟨aOf n k m0, aOf n k ms, (aOf_mem hk hkn hm0).1, (hmono.le_iff_le hm0 hms).2 hle,
    (aOf_mem hk hkn hms).2, key, fun hk1 => ⟨?_, ?_⟩, fun hk1 => ⟨?_, ?_⟩⟩
  · congr 1
    refine le_antisymm hle ((HS m0 hm0).1.1 ?_)
    rw [← (aS_order hk hkn hm0.1).2.2.2 hk1]; exact (H0 m0 hm0).1.2 le_rfl
  · rintro a ⟨ha0, ha1⟩
    obtain ⟨α, hα, hr, hz, -⟩ := ratio_rand hk hkn ha0 ha1
    rw [hr]
    refine ratio_eq_of_zero ha0 hk hkn.le _ ?_
    rw [std_single hk hkn hα.1 ha0.le ha1 hk1, hz]
  · refine hmono hm0 hms (lt_of_le_of_ne hle fun he => ?_)
    have h1 := (H0 m0 hm0).2.2 rfl
    have h2 := (HS m0 hm0).2.2 he
    have h3 := (aS_order (n := n) hk hkn hm0.1).2.2.1 (h1.trans h2.symm)
    omega
  · rintro a ⟨ha0, ha1⟩
    constructor
    · intro h
      by_contra hc
      push Not at hc
      obtain ⟨α, hα, -, -, -, -, h3, hs⟩ := key a ⟨ha0, ha1⟩
      rw [h3.2 (((hmono.le_iff_le hm0 hms).2 hle).trans hc), hs.2 hc] at h
      exact lt_irrefl _ h
    · intro h
      obtain ⟨α, hα, hr, hz, hV, hrc, -⟩ := ratio_rand hk hkn ha0 ha1
      rw [hr]
      refine lt_ratio_of_neg ha0 hk hkn.le _ ha1.le ?_
      rw [← hz]
      refine std_lt_rand hk hkn hα.1 ha0.le ha1 hk1 hrc (not_le.1 fun hc => ?_)
      have h1 := std_eq_high hk hkn hα.1 ha0.le ha1 hc
      have h2 : Va n k α a = 0 := by
        have := h1.2; rwa [hz, eq_comm, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at this
      have h3 := (Va_eq_zero_iff hk hkn hα.1).1 h2
      rw [h3] at hc h
      have h4 := (HS α hα).1.1 hc
      exact absurd h (not_lt.2 ((hmono.le_iff_le hms hα).2 h4))

end RMUA
