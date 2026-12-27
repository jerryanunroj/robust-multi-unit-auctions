import RobustMultiUnitAuctions.JointLoss
import RobustMultiUnitAuctions.Theorem6

/-!
# Proposition 1: positively dependent values (proof in Appendix A.3)

* `proposition1` : the auction of Theorem 1 stays optimal, the value does not change, and i.i.d.
  draws from `F⋆` are still a worst case.
* `proposition1_ratio` : the same for the optimal revenue ratio.
* `proposition1_reserve` : the same for the best common reserve, and for standard mechanisms where
  the common reserve attains their value.
* `dependence_needed` : with one unit and two buyers of whom a random one has value `1` and the other
  the floor value, the loss of the auction exceeds the value.
-/

namespace RMUA
open Finset MeasureTheory Set Filter

variable {n k : ℕ} {a b lam : ℝ}

/-! ### Values over joint laws -/

theorem worstLoss_le_worstLossJ (M : Mechanism n k a b) :
    worstLoss lam M ≤ worstLossJ (DepLaws n a b) lam M :=
  iSup₂_le fun F hF => le_iSup₂ (f := fun H (_ : H ∈ DepLaws n a b) => lossJ lam M H) (iid n F)
    (mem_depLaws_iid hF)

theorem valueJ_eq {𝓒 : Set (Mechanism n k a b)} {M : Mechanism n k a b} (hM : M ∈ 𝓒) {V : EReal}
    (hv : value lam 𝓒 = V) (hup : ∀ H ∈ DepLaws n a b, lossJ lam M H ≤ V) :
    valueJ (DepLaws n a b) lam 𝓒 = V ∧ IsOptimalJ (DepLaws n a b) lam 𝓒 M := by
  have h1 : worstLossJ (DepLaws n a b) lam M ≤ V := iSup₂_le hup
  have h2 : V ≤ valueJ (DepLaws n a b) lam 𝓒 := hv ▸
    iInf₂_mono fun M' _ => worstLoss_le_worstLossJ M'
  have h3 : valueJ (DepLaws n a b) lam 𝓒 ≤ worstLossJ (DepLaws n a b) lam M :=
    iInf₂_le (f := fun M' _ => worstLossJ (DepLaws n a b) lam M') M hM
  exact ⟨le_antisymm (h3.trans h1) h2, hM, le_antisymm (h1.trans h2) h3⟩

theorem lossJ_nonpos_iff (M : Mechanism n k a b) {H : Measure (Fin n → ℝ)} (hH : 0 < benchJ k H)
    (α : ℝ) : ((α : ℝ) : EReal) ≤ RevJ M H / ((benchJ k H : ℝ) : EReal) ↔ lossJ α M H ≤ 0 := by
  have h1 : (0 : EReal) < ((benchJ k H : ℝ) : EReal) := EReal.coe_pos.2 hH
  rw [EReal.le_div_iff_mul_le h1 (EReal.coe_ne_top _), ← EReal.coe_mul]
  unfold lossJ
  generalize α * benchJ k H = u
  induction RevJ M H with
  | bot =>
    rw [EReal.coe_sub_bot]
    exact ⟨fun h => absurd (le_bot_iff.1 h) (EReal.coe_ne_bot _), fun h => absurd (top_le_iff.1 h) (by simp)⟩
  | top =>
    rw [show (u : EReal) - ⊤ = ⊥ from by simp [sub_eq_add_neg]]
    exact ⟨fun _ => bot_le, fun _ => le_top⟩
  | coe x => norm_cast; constructor <;> intro h <;> linarith

theorem worstRatioJ_le (M : Mechanism n k a b) :
    worstRatioJ (DepLaws n a b) M ≤ worstRatio M :=
  le_iInf₂ fun F hF => iInf₂_le
    (f := fun H (_ : H ∈ {H | H ∈ DepLaws n a b ∧ 0 < benchJ k H}) =>
      RevJ M H / ((benchJ k H : ℝ) : EReal)) (iid n F) ⟨mem_depLaws_iid hF.1, hF.2⟩

/-! ### The auction of Theorem 1 -/

namespace ThrHyp
variable {x c : ℝ} (H : ThrHyp n k lam a x c) {S : Set ℝ} (hS : FormatRule n k lam x c S)

/-- The tail of the worst law is one below the thresholds and an interior maximizer above. -/
theorem levels : ∀ᵐ t ∂(volume.restrict (Set.Ioo a 1)),
    (t < erU x c ∧ tail (erLaw x c) t = 1 ∧ dV n k lam x c S t = 0 ∧ dP n k lam x c S t = 0 ∧
      (thrLottery H hS).cdf t = 0) ∨
    (erU x c < t ∧ tail (erLaw x c) t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1,
      q ≠ tail (erLaw x c) t →
      ell n k lam (t * dV n k lam x c S t) ((t - a) * dP n k lam x c S t)
        ((thrLottery H hS).cdf t) q <
      ell n k lam (t * dV n k lam x c S t) ((t - a) * dP n k lam x c S t)
        ((thrLottery H hS).cdf t) (tail (erLaw x c) t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Measure.ae_ne volume (erU x c))] with t ht hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : t ∉ Set.Ioo (erU x c) 1 := fun h' => absurd h'.1 (not_lt.2 h.le)
    refine Or.inl ⟨h, tail_erLaw_low H.hx H.hx1.le H.hc h.le ht.2, ?_, ?_, H.cdf_low hS ht.1.le h.le⟩
    · unfold dV; rw [if_neg (fun h' => h1 h'.1)]
    · unfold dP; rw [if_neg (fun h' => h1 h'.1)]
  · have ht' : t ∈ Set.Ioo (erU x c) 1 := ⟨h, ht.2⟩
    have e : tail (erLaw x c) t = qs x c t := tail_erLaw_high H.hx H.hx1.le H.hc h.le ht.2
    refine Or.inr ⟨h, e ▸ H.qmem ht', fun q hq hq' => ?_⟩
    rw [e] at hq' ⊢
    rw [H.cdf_eq_Gthr hS ⟨h.le, ht.2⟩]
    exact ell_lt_of_slope_zero H.hk H.hkn (mul_nonneg (by linarith [ht.1]) (H.dP_nonneg t))
      (H.Gthr_pos ht') (H.qmem ht').1 (H.qmem ht').2 (H.slope_zero hS ht') hq hq'

theorem lossJ_le (ha0 : 0 ≤ a) {μ : Measure (Fin n → ℝ)} (hμ : μ ∈ DepLaws n a 1) :
    lossJ lam (thrAuction ha0 H hS).toMechanism μ ≤ ((psi n k lam x c : ℝ) : EReal) := by
  rw [← H.loss_star hS ha0]
  refine (H.has hS).lossJ_le_of_levels ha0 _ H.hkn H.hlam.le H.isLaw ?_ hμ.1 hμ.2
  filter_upwards [H.levels hS] with t ht
  rcases ht with ⟨_, h⟩ | ⟨_, h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, fun q hq => ?_⟩
    by_cases h : q = tail (erLaw x c) t
    · rw [h]
    · exact (h2 q hq h).le

end ThrHyp

/-- **Proposition 1 (positive dependence).** Let `k<n`, `0≤a<1` and `λ>0`, and let Nature choose any
positively dependent joint law of values in `[a,1]`. The auction of Theorem 1 loses at most `V(λ,a)`
against each of them and is optimal; the minimax `λ`-regret equals the one for i.i.d. values; and
i.i.d. draws from `F⋆` remain a worst case, for this auction and as a bound for every seller. -/
theorem proposition1 (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {S : Set ℝ} (hS : FormatRule n k lam (xOpt n k lam a) (cOpt n k lam a) S) :
    let M := (Mstar hk hkn hlam ha0 ha1 hS).toMechanism
    let V : EReal := ((Vopt n k lam a : ℝ) : EReal)
    let F := Fstar n k lam a
    (∀ H ∈ DepLaws n a 1, lossJ lam M H ≤ V) ∧
    IsOptimalJ (DepLaws n a 1) lam (univ : Set (Mechanism n k a 1)) M ∧
    valueJ (DepLaws n a 1) lam (univ : Set (Mechanism n k a 1)) = V ∧
    value lam (univ : Set (Mechanism n k a 1)) = V ∧
    iid n F ∈ DepLaws n a 1 ∧ lossJ lam M (iid n F) = V ∧
    ∀ M' : Mechanism n k a 1, V ≤ lossJ lam M' (iid n F) := by
  obtain ⟨_, h1, _, _, h2, h3, _, _⟩ := theorem1 hk hkn hlam ha0 ha1 hS
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hup : ∀ μ ∈ DepLaws n a 1, lossJ lam (Mstar hk hkn hlam ha0 ha1 hS).toMechanism μ ≤
      ((Vopt n k lam a : ℝ) : EReal) := fun μ hμ => H.lossJ_le hS ha0 hμ
  have h4 := valueJ_eq (mem_univ _) h3 hup
  exact ⟨hup, h4.2, h4.1, h3, mem_depLaws_iid H.isLaw, h1, h2⟩

/-- **Proposition 1 for the ratio.** The optimal ratio, and the auction that attains it, are the same
when Nature may choose any positively dependent joint law. -/
theorem proposition1_ratio (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1),
      ratio (univ : Set (Mechanism n k a 1)) = ((α : ℝ) : EReal) ∧
      ratioJ (DepLaws n a 1) (univ : Set (Mechanism n k a 1)) = ((α : ℝ) : EReal) ∧
      ∀ {S : Set ℝ} (hS : FormatRule n k α (xOpt n k α a) (cOpt n k α a) S),
        worstRatioJ (DepLaws n a 1) (Mstar hk hkn hα.1 ha0.le ha1 hS).toMechanism =
          ((α : ℝ) : EReal) := by
  obtain ⟨α, hα, hz, hr, _⟩ := ratio_zero (𝓒 := (univ : Set (Mechanism n k a 1))) ha0 ha1.le hk
    hkn.le (subset_univ _) (value_one_pos hk hkn ha0.le ha1)
  have hV : Vopt n k α a = 0 := by
    have := hz
    rw [value_univ hk hkn hα.1 ha0.le ha1, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at this
    exact this
  have hle : ratioJ (DepLaws n a 1) (univ : Set (Mechanism n k a 1)) ≤ ((α : ℝ) : EReal) := by
    rw [← hr]; exact iSup₂_mono fun M _ => worstRatioJ_le M
  have hge : ∀ {S : Set ℝ} (hS : FormatRule n k α (xOpt n k α a) (cOpt n k α a) S),
      ((α : ℝ) : EReal) ≤
        worstRatioJ (DepLaws n a 1) (Mstar hk hkn hα.1 ha0.le ha1 hS).toMechanism := by
    intro S hS
    refine le_iInf₂ fun μ hμ => (lossJ_nonpos_iff _ hμ.2 α).2 ?_
    have := (proposition1 hk hkn hα.1 ha0.le ha1 hS).1 μ hμ.1
    rwa [hV] at this
  have hsup : ∀ M : Mechanism n k a 1, worstRatioJ (DepLaws n a 1) M ≤
      ratioJ (DepLaws n a 1) (univ : Set (Mechanism n k a 1)) := fun M =>
    le_iSup₂ (f := fun M' (_ : M' ∈ (univ : Set (Mechanism n k a 1))) =>
      worstRatioJ (DepLaws n a 1) M') M (mem_univ M)
  obtain ⟨S₀, hS₀⟩ := exists_formatRule (a := a) hk hkn hα.1 ha1
  exact ⟨α, hα, hr, le_antisymm hle ((hge hS₀).trans (hsup _)),
    fun hS => le_antisymm ((hsup _).trans hle) (hge hS)⟩

/-! ### Common reserves and standard mechanisms -/

theorem ResHyp.lossJ_le {p s : ℝ} (H : ResHyp n k lam a p s) {μ : Measure (Fin n → ℝ)}
    (hμ : μ ∈ DepLaws n a 1) :
    lossJ lam (lotteryAuction H.ha0 H.ha1.le H.hkn.le H.lottery).toMechanism μ ≤
      lossJ lam (lotteryAuction H.ha0 H.ha1.le H.hkn.le H.lottery).toMechanism
        (iid n (gapLaw a p s)) := by
  refine H.lottery_has.lossJ_le_of_levels H.ha0 _ H.hkn H.hlam.le H.isLaw ?_ hμ.1 hμ.2
  filter_upwards [H.pointwise, ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Measure.ae_ne volume s)] with t h ht hts
  have hle : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      ell n k lam (t * resDens n k lam p s t) ((t - a) * 0) (H.lottery.cdf t) q ≤
        ell n k lam (t * resDens n k lam p s t) ((t - a) * 0) (H.lottery.cdf t)
          (tail (gapLaw a p s) t) := fun q hq => by
    by_cases h' : q = tail (gapLaw a p s) t
    · rw [h']
    · exact (h q hq h').le
  rcases lt_or_gt_of_ne hts with h1 | h1
  · have e := tail_gap_low H.has H.hs0 H.hs1 H.hp0 H.hp1 ht.1.le h1
    rcases H.hp1.eq_or_lt with h2 | h2
    · refine Or.inl ⟨e.trans h2, ?_, rfl, ?_⟩
      · unfold resDens; rw [if_neg (fun h3 => not_lt.2 h1.le h3.1)]
      · rw [H.lottery_cdf ⟨ht.1.le, ht.2.le⟩]; unfold Kcdf
        rw [if_pos h1, h2]; unfold RMUA.h; rw [D_one H.hkn]; simp
    · exact Or.inr ⟨by rw [e]; exact ⟨H.hp0, h2⟩, hle⟩
  · have e := tail_gap_high H.has H.hs0 H.hs1 H.hp0 H.hp1 h1.le ht.2
    have hqm := H.q_mem ⟨h1, ht.2.le⟩
    exact Or.inr ⟨by rw [e]; exact ⟨H.y0.trans_le hqm.1, hqm.2.trans_le H.hp1⟩, hle⟩

/-- **Proposition 1 for common reserves.** The best random reserve of Theorem 4 keeps its worst-case
loss `V_R(λ,a)` and remains optimal among common reserves under positive dependence. Whenever it
attains the value of the standard mechanisms under independence, it remains optimal among them. -/
theorem proposition1_reserve (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∃ ℓ : Lottery a 1, ℓ.KP = 0 ∧
      (∀ t ∈ Set.Icc a 1, ℓ.cdf t = Kcdf n k lam (pR n k lam a) (sR n k lam a) t) ∧
      let M := (lotteryAuction ha0 ha1.le hkn.le ℓ).toMechanism
      (∀ H ∈ DepLaws n a 1, lossJ lam M H ≤ ((VR n k lam a : ℝ) : EReal)) ∧
      IsOptimalJ (DepLaws n a 1) lam (randReserve n k a 1) M ∧
      valueJ (DepLaws n a 1) lam (randReserve n k a 1) = ((VR n k lam a : ℝ) : EReal) ∧
      (value lam (standard n k a 1) = value lam (randReserve n k a 1) →
        IsOptimalJ (DepLaws n a 1) lam (standard n k a 1) M ∧
        valueJ (DepLaws n a 1) lam (standard n k a 1) = ((VR n k lam a : ℝ) : EReal)) := by
  have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
  have hv : value lam (randReserve n k a 1) = ((VR n k lam a : ℝ) : EReal) :=
    (theorem4 (n := n) hk hkn hlam ha0 ha1).2.2
  have hmem : (lotteryAuction (n := n) ha0 ha1.le hkn.le H.lottery).toMechanism ∈
      randReserve n k a 1 := ⟨ha0, ha1.le, hkn.le, _, H.lottery_KP, rfl⟩
  have hup : ∀ μ ∈ DepLaws n a 1,
      lossJ lam (lotteryAuction ha0 ha1.le hkn.le H.lottery).toMechanism μ ≤
        ((VR n k lam a : ℝ) : EReal) := by
    intro μ hμ
    refine (H.lossJ_le hμ).trans (le_of_eq ?_)
    rw [lossJ_iid, loss_lottery ha0 _ hkn.le _ lam H.isLaw, EReal.coe_eq_coe_iff]
    exact H.loss_eq.trans (VR_eq hk hkn hlam ha0 ha1).symm
  have h1 := valueJ_eq hmem hv hup
  refine ⟨H.lottery, H.lottery_KP, fun t ht => H.lottery_cdf ht, hup, h1.2, h1.1, fun hs => ?_⟩
  have h2 := valueJ_eq (randReserve_subset hk hmem) (hs.trans hv) hup
  exact ⟨h2.2, h2.1⟩

/-! ### The example without positive dependence -/

/-- One randomly chosen buyer out of two has value `1`, the other has the floor value `a`. -/
noncomputable def oneHigh (a : ℝ) : Measure (Fin 2 → ℝ) :=
  (2⁻¹ : ENNReal) • Measure.dirac ![1, a] + (2⁻¹ : ENNReal) • Measure.dirac ![a, 1]

instance : IsProbabilityMeasure (oneHigh a) := ⟨by
  unfold oneHigh; simp [ENNReal.inv_two_add_inv_two]⟩

theorem isJointLaw_oneHigh (ha : a ≤ 1) : IsJointLaw 2 a 1 (oneHigh a) := by
  refine ⟨inferInstance, ?_⟩
  have h1 : (![1, a] : Fin 2 → ℝ) ∈ box 2 a 1 := by intro i; fin_cases i <;> simp [ha]
  have h2 : (![a, 1] : Fin 2 → ℝ) ∈ box 2 a 1 := by intro i; fin_cases i <;> simp [ha]
  unfold oneHigh
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply,
    Measure.dirac_apply, Set.indicator_of_notMem (by simpa using h1),
    Set.indicator_of_notMem (by simpa using h2)]
  simp

theorem integral_oneHigh (φ : ℕ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a 1) :
    ∫ v, φ (cnt (Ioi t) v) ∂(oneHigh a) = φ 1 := by
  have c1 : cnt (Ioi t) (![1, a] : Fin 2 → ℝ) = 1 := by
    rw [← Nat.cast_inj (R := ℝ), cnt_eq_sum]
    rw [Fin.sum_univ_two]; simp [Set.indicator, ht.2, not_lt.2 ht.1.le]
  have c2 : cnt (Ioi t) (![a, 1] : Fin 2 → ℝ) = 1 := by
    rw [← Nat.cast_inj (R := ℝ), cnt_eq_sum]
    rw [Fin.sum_univ_two]; simp [Set.indicator, ht.2, not_lt.2 ht.1.le]
  unfold oneHigh
  rw [integral_add_measure (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
    (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, c1, c2]
  simp; ring

/-- With two buyers and one unit, a level with an interior maximum loses more at one high value. -/
theorem two_buyer_level {φ : ℕ → ℝ} {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (h0 : φ 0 = 0)
    (hmax : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ q → binE 2 φ z < binE 2 φ q) : binE 2 φ q < φ 1 := by
  have h1 : IsLocalMax (binE 2 φ) q := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with z hz
    by_cases h : z = q
    · rw [h]
    · exact (hmax z ⟨hz.1.le, hz.2.le⟩ h).le
  have h2 := h1.hasDerivAt_eq_zero (hasDerivAt_binE 2 φ q)
  have h3 := hmax 0 ⟨le_rfl, zero_le_one⟩ hq.1.ne
  rw [binE_zero, h0] at h3
  have e : binE 2 φ q = 2 * q * (1 - q) * φ 1 + q ^ 2 * φ 2 := by
    simp [binE, binP, Finset.sum_range_succ, h0]; ring
  have e2 : (1 - q) * φ 1 + q * (φ 2 - φ 1) = 0 := by
    simp [binE, binP, Finset.sum_range_succ, h0] at h2; linarith
  have e3 : binE 2 φ q = q * φ 1 := by rw [e]; linear_combination q * e2
  rw [e3] at h3 ⊢
  have h4 : 0 < φ 1 := by by_contra h; nlinarith [hq.1, not_lt.1 h]
  nlinarith [hq.2]

/-- **Positive dependence cannot be dropped.** Against `oneHigh a` the auction of Theorem 1 loses
strictly more than `V(λ,a)`. -/
theorem dependence_needed (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) {S : Set ℝ}
    (hS : FormatRule 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S) :
    IsJointLaw 2 a 1 (oneHigh a) ∧ ((Vopt 2 1 lam a : ℝ) : EReal) <
      lossJ lam (Mstar (n := 2) (k := 1) le_rfl one_lt_two hlam ha0 ha1 hS).toMechanism
        (oneHigh a) := by
  refine ⟨isJointLaw_oneHigh ha1.le, ?_⟩
  have H := thrHyp_opt (n := 2) (k := 1) (a := a) le_rfl one_lt_two hlam ha1
  haveI := H.isLaw.prob
  rw [← (theorem1 (n := 2) (k := 1) le_rfl one_lt_two hlam ha0 ha1 hS).2.1, ← lossJ_iid]
  have hlev := H.levels hS
  have hint := fun (μ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) =>
    ((H.has hS).integrable_levelφ (k := 1) (lam := lam) ha1.le μ).integral_prod_right
  have e1 := (H.has hS).lossJ_lottery (k := 1) (lam := lam) ha0 (H.ha.trans H.u_lt_one.le)
    H.hkn.le (isJointLaw_oneHigh ha1.le)
  have e2 := (H.has hS).lossJ_lottery (k := 1) (lam := lam) ha0 (H.ha.trans H.u_lt_one.le)
    H.hkn.le (isJointLaw_iid (n := 2) H.isLaw)
  unfold Mstar thrAuction Fstar
  rw [e1, e2, EReal.coe_lt_coe_iff]
  refine add_lt_add_right ?_ _
  have key : ∀ᵐ t ∂(volume.restrict (Set.Ioo a 1)),
      (∫ v, levelφ 2 1 lam (t * dV 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t) ((t - a) * dP 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t)
        ((thrLottery H hS).cdf t) (cnt (Ioi t) v) ∂(iid 2 (erLaw (xOpt 2 1 lam a) (cOpt 2 1 lam a))) ≤
      ∫ v, levelφ 2 1 lam (t * dV 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t) ((t - a) * dP 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t)
        ((thrLottery H hS).cdf t) (cnt (Ioi t) v) ∂(oneHigh a)) ∧
      (erU (xOpt 2 1 lam a) (cOpt 2 1 lam a) < t →
      ∫ v, levelφ 2 1 lam (t * dV 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t) ((t - a) * dP 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t)
        ((thrLottery H hS).cdf t) (cnt (Ioi t) v) ∂(iid 2 (erLaw (xOpt 2 1 lam a) (cOpt 2 1 lam a))) <
      ∫ v, levelφ 2 1 lam (t * dV 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t) ((t - a) * dP 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t)
        ((thrLottery H hS).cdf t) (cnt (Ioi t) v) ∂(oneHigh a)) := by
    filter_upwards [hlev, ae_restrict_mem measurableSet_Ioo] with t h ht
    rw [integral_oneHigh _ ht, integral_cnt _ measurableSet_Ioi]
    rcases h with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2⟩
    · refine ⟨?_, fun h => absurd h (not_lt.2 h0.le)⟩
      have h1' : (erLaw (xOpt 2 1 lam a) (cOpt 2 1 lam a)).real (Ioi t) = 1 := h1
      rw [h1', h2, h3, h4, binE_one]; simp [levelφ]
    · have h5 := two_buyer_level (φ := levelφ 2 1 lam (t * dV 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t)
        ((t - a) * dP 2 1 lam (xOpt 2 1 lam a) (cOpt 2 1 lam a) S t) ((thrLottery H hS).cdf t)) h1 (by simp [levelφ, bfun])
        fun z hz hne => by rw [binE_levelφ, binE_levelφ]; exact h2 z hz hne
      exact ⟨h5.le, fun _ => h5⟩
  refine lt_of_le_of_ne (integral_mono_ae (hint _ inferInstance) (hint _ inferInstance)
    (key.mono fun t h => h.1)) fun heq => ?_
  have h0 := (integral_eq_iff_of_ae_le (hint _ inferInstance) (hint _ inferInstance)
    (key.mono fun t h => h.1)).1 heq
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a 1)),
      ¬ erU (xOpt 2 1 lam a) (cOpt 2 1 lam a) < t := by
    filter_upwards [h0, key] with t h2 h3 h4
    exact (h3.2 h4).ne h2
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at h1
  have h2 : volume (Set.Ioo (erU (xOpt 2 1 lam a) (cOpt 2 1 lam a)) 1) = 0 :=
    measure_mono_null (fun t ht => by
      refine Set.mem_inter ?_ ⟨H.ha.trans_lt ht.1, ht.2⟩
      simpa using ht.1) h1
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith [H.u_lt_one]

end RMUA
