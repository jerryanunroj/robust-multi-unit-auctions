import RobustMultiUnitAuctions.Scaling

/-!
# Endpoints (Appendix E.1)

The zero floor `a=0<b` and the degenerate interval `b=0`. Nonpositive weights and `a=b` are in
`Ratio.lean` (`value_nonpos`, `value_degenerate`, `ratio_degenerate`).
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam x s t : ℝ}

/-- If `b=0` no law has a positive benchmark. -/
theorem no_benchmark (hkn : k ≤ n) {F : Measure ℝ} (hF : IsLaw 0 0 F) : Bench n k F = 0 := by
  have := Bench_mem (n := n) (k := k) hF hkn
  exact le_antisymm (by simpa using this.2) (by simpa using this.1)

/-- With `a=0` every seller's guaranteed ratio is at most zero. -/
theorem worstRatio_zero_floor (hk : 1 ≤ k) (hkn : k ≤ n) (M : Mechanism n k 0 1) : worstRatio M ≤ 0 := by
  have hn : 1 ≤ n := hk.trans hkn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ x ∈ Set.Ioo (0 : ℝ) 1, worstRatio M ≤ (((I n k x)⁻¹ : ℝ) : EReal) := by
    intro x hx
    have hu : (0 : ℝ) ≤ erU x 0 := by unfold erU; linarith [hx.1]
    have hF := isLaw_erLaw (a := 0) hx.1 hx.2.le one_pos hu
    have hI := I_pos (n := n) hk hx.1 hx.2
    have hA := A_nonneg (n := n) (k := k) hx.1.le hx.2.le
    have hA2 := A_le_nq (n := n) (k := k) hx.1.le hx.2.le
    have hBench : Bench n k (erLaw x 0) = W n k x := by
      rw [Bench_erLaw (a := 0) hx.1 hx.2.le one_pos hkn hu]; ring
    have hW : 0 < W n k x := by
      unfold W; have := mul_pos (mul_pos hn0 hx.1) hI; linarith
    have hp : 0 < Bench n k (erLaw x 0) := by rw [hBench]; exact hW
    refine (iInf₂_le (f := fun F _ => Rev M F / ((Bench n k F : ℝ) : EReal)) _ ⟨hF, hp⟩).trans ?_
    refine (ratio_le_iff hp M _).2 (le_trans ?_ (psi_le_loss M hkn le_rfl hx.1 hx.2.le le_rfl one_pos hu _))
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    unfold psi W
    have h1 : 0 ≤ (I n k x)⁻¹ * A n k x := mul_nonneg (inv_nonneg.2 hI.le) hA
    have h2 : (I n k x)⁻¹ * (n * x * I n k x) = n * x := by field_simp
    nlinarith
  have hlim : Tendsto (fun x => (((I n k x)⁻¹ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp (tendsto_I_zero hk).inv_tendsto_atTop
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx using key x hx

/-- Every threshold lottery has nonnegative revenue at every law. -/
theorem Rev_lottery_nonneg (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b) {F : Measure ℝ}
    (hF : IsLaw a b F) : 0 ≤ Rev (lotteryAuction ha hab hkn ℓ).toMechanism F := by
  haveI := hF.prob
  have h1 : eexp (iid n F) (fun _ => (0 : ℝ)) ≤ Rev (lotteryAuction ha hab hkn ℓ).toMechanism F :=
    eexp_mono_ae (Eventually.of_forall fun v => Finset.sum_nonneg fun i _ =>
      integral_nonneg fun ω => (critPay_mem ha hab v i).1)
  refine le_trans (le_of_eq ?_) h1
  rw [eexp_of_integrable (integrable_const _)]; simp

/-- **Zero floor.** If `a=0<b`, every class containing the no-reserve auction has ratio zero, and so does
the class that must sell every unit. -/
theorem ratio_zero_floor (hb : 0 < b) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∀ 𝓒 : Set (Mechanism n k 0 b), noReserve n k 0 b ⊆ 𝓒 → ratio 𝓒 = 0) ∧
      ratio (mandatory n k 0 b) = 0 := by
  have hup : ∀ 𝓒 : Set (Mechanism n k 0 b), ratio 𝓒 ≤ 0 := fun 𝓒 => by
    have h1 : ratio 𝓒 ≤ ratio (univ : Set (Mechanism n k 0 b)) :=
      iSup₂_le fun M _ => le_iSup₂ (f := fun M (_ : M ∈ univ) => worstRatio M) M (mem_univ _)
    refine h1.trans ?_
    rw [ratio_scale hb (mul_zero b).symm (mul_one b).symm zero_le_one hkn (classScale_univ hb _ _)]
    exact iSup₂_le fun M _ => worstRatio_zero_floor hk hkn M
  have hlow : ∀ ℓ : Lottery 0 b, 0 ≤ worstRatio (lotteryAuction le_rfl hb.le hkn ℓ).toMechanism := fun ℓ =>
    le_iInf₂ fun F hF => EReal.div_nonneg (Rev_lottery_nonneg le_rfl hb.le hkn ℓ hF.1)
      (EReal.coe_nonneg.2 (show (0 : ℝ) < Bench n k F from hF.2).le)
  refine ⟨fun 𝓒 h => le_antisymm (hup 𝓒) ?_, le_antisymm (hup _) ?_⟩
  · exact (hlow _).trans (le_iSup₂ (f := fun M (_ : M ∈ 𝓒) => worstRatio M) _
      (h (mem_noReserve_iff.2 ⟨le_rfl, hb.le, hkn, rfl⟩)))
  · let ℓ : Lottery 0 b := ⟨0, Measure.dirac 0, by rw [zero_add]; infer_instance, by simp [hb.le]⟩
    exact (hlow ℓ).trans (le_iSup₂ (f := fun M (_ : M ∈ mandatory n k 0 b) => worstRatio M) _
      (lottery_pool_mandatory le_rfl hb.le hkn ℓ rfl))

section
variable (hb : 0 < b) (hk : 1 ≤ k) (hkn : k ≤ n)
include hb hk hkn

theorem Rev_vick_zero (hs : s ∈ Set.Icc 0 b) {F : Measure ℝ} (hF : IsLaw 0 b F) :
    Rev (vick n k le_rfl hb.le hkn s hs).toMechanism F =
      ((s * A n k (wtail F s) + ∫ t in s..b, C n k (tail F t) : ℝ) : EReal) := Rev_vick le_rfl hb.le hkn hs hF

/-- **Any strictly positive reserve guarantees zero**: it earns nothing at positive point masses below it. -/
theorem positive_reserve_zero (hs : s ∈ Set.Icc 0 b) (hs0 : 0 < s) :
    worstRatio (vick n k le_rfl hb.le hkn s hs).toMechanism = 0 ∧
    ∀ u ∈ Set.Ioo 0 s, 0 < Bench n k (Measure.dirac u) ∧
      Rev (vick n k le_rfl hb.le hkn s hs).toMechanism (Measure.dirac u) = 0 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have key : ∀ u ∈ Set.Ioo 0 s, 0 < Bench n k (Measure.dirac u) ∧
      Rev (vick n k le_rfl hb.le hkn s hs).toMechanism (Measure.dirac u) = 0 := fun u hu => by
    refine ⟨?_, ?_⟩
    · have := Bench_mem (n := n) (k := k) (isLaw_dirac (a := u) (b := u) ⟨le_rfl, le_rfl⟩) hkn
      exact (mul_pos hk0 hu.1).trans_le this.1
    · rw [Rev_vick_zero hb hk hkn hs (isLaw_dirac ⟨hu.1.le, hu.2.le.trans hs.2⟩), wtail_dirac, if_neg (not_le.2 hu.2),
        A_zero, mul_zero, zero_add]
      rw [intervalIntegral.integral_congr (g := fun _ => 0)]
      · simp
      · intro t ht
        rw [uIcc_of_le hs.2] at ht
        beta_reduce
        rw [tail_dirac, if_neg (not_lt.2 (hu.2.le.trans ht.1)), C_zero]
  refine ⟨le_antisymm ?_ (le_iInf₂ fun F hF => EReal.div_nonneg (Rev_lottery_nonneg le_rfl hb.le hkn _ hF.1)
      (EReal.coe_nonneg.2 (show (0 : ℝ) < Bench n k F from hF.2).le)), key⟩
  have hu : s / 2 ∈ Set.Ioo 0 s := ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := key _ hu
  refine (iInf₂_le (f := fun F _ => Rev (vick n k le_rfl hb.le hkn s hs).toMechanism F / ((Bench n k F : ℝ) : EReal))
    _ ⟨isLaw_dirac ⟨hu.1.le, hu.2.le.trans hs.2⟩, h1⟩).trans ?_
  beta_reduce
  rw [h2, EReal.zero_div]

/-- A positive benchmark puts positive probability above some positive level. -/
theorem exists_pos_level {F : Measure ℝ} (hF : IsLaw 0 b F) (h : 0 < Bench n k F) :
    ∃ s ∈ Set.Ioc 0 b, 0 < tail F s := by
  haveI := hF.prob
  by_contra hc
  push Not at hc
  refine h.ne' ?_
  rw [Bench_eq hF hb.le hkn, mul_zero, zero_add,
    intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ]
  · simp
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hb.le] at ht
    rw [le_antisymm (hc t ht) (tail_nonneg F t), A_zero]

/-- **No single law with a positive benchmark forces a zero ratio on every auction**: some positive price
earns a positive amount. -/
theorem no_law_forces_zero {F : Measure ℝ} (hF : IsLaw 0 b F) (h : 0 < Bench n k F) :
    ∃ (s : ℝ) (hs : s ∈ Set.Icc 0 b), 0 < s ∧
      0 < Rev (vick n k le_rfl hb.le hkn s hs).toMechanism F / ((Bench n k F : ℝ) : EReal) := by
  haveI := hF.prob
  obtain ⟨s, hs, hq⟩ := exists_pos_level hb hk hkn hF h
  refine ⟨s, ⟨hs.1.le, hs.2⟩, hs.1, EReal.div_pos ?_ (EReal.coe_pos.2 h) (EReal.coe_ne_top _)⟩
  rw [Rev_vick_zero hb hk hkn _ hF, EReal.coe_pos]
  have h1 : 0 < s * A n k (wtail F s) :=
    mul_pos hs.1 (A_pos hk (hk.trans hkn) (hq.trans_le (tail_le_wtail F s)) (wtail_le_one F s))
  have h2 : 0 ≤ ∫ t in s..b, C n k (tail F t) := intervalIntegral.integral_nonneg hs.2 fun t _ =>
    C_nonneg (tail_mem F t).1 (tail_mem F t).2
  linarith

/-- **No reserve with `k<n`**: the guaranteed ratio is zero but no law attains it. -/
theorem noReserve_not_attained (hkn' : k < n) :
    worstRatio (vick n k le_rfl hb.le hkn 0 ⟨le_rfl, hb.le⟩).toMechanism = 0 ∧
    ∀ F ∈ Laws 0 b, 0 < Bench n k F →
      0 < Rev (vick n k le_rfl hb.le hkn 0 ⟨le_rfl, hb.le⟩).toMechanism F / ((Bench n k F : ℝ) : EReal) := by
  constructor
  · refine le_antisymm ?_ (le_iInf₂ fun F hF => EReal.div_nonneg (Rev_lottery_nonneg le_rfl hb.le hkn _ hF.1)
      (EReal.coe_nonneg.2 (show (0 : ℝ) < Bench n k F from hF.2).le))
    rw [← (ratio_zero_floor hb hk hkn).1 _ (Subset.refl (noReserve n k 0 b))]
    exact le_iSup₂ (f := fun M (_ : M ∈ noReserve n k 0 b) => worstRatio M) _
      (mem_noReserve_iff.2 ⟨le_rfl, hb.le, hkn, rfl⟩)
  · intro F hF h
    haveI := hF.prob
    obtain ⟨s, hs, hq⟩ := exists_pos_level hb hk hkn hF h
    refine EReal.div_pos ?_ (EReal.coe_pos.2 h) (EReal.coe_ne_top _)
    rw [Rev_vick_zero hb hk hkn _ hF, EReal.coe_pos, zero_mul, zero_add]
    have i := fun x y => intervalIntegrable_comp_tail F (continuous_C (n := n) (k := k)) x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 s) (i s b)]
    have h2 : 0 ≤ ∫ t in s..b, C n k (tail F t) := intervalIntegral.integral_nonneg hs.2 fun t _ =>
      C_nonneg (tail_mem F t).1 (tail_mem F t).2
    have h3 : 0 < ∫ t in (0 : ℝ)..s, C n k (tail F t) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (i 0 s) (fun t ht => ?_) hs.1
      have h4 : 0 < tail F t := hq.trans_le (tail_antitone F ht.2.le)
      rcases (tail_le_one F t).lt_or_eq with h5 | h5
      · exact C_pos hk hkn' h4 h5
      · rw [h5, C_one hkn']; exact_mod_cast hk
    linarith

end

/-- For `k=n` the floor price of zero earns zero at every law. -/
theorem noReserve_full_zero (hb : 0 < b) (hn : 1 ≤ n) {F : Measure ℝ} (hF : IsLaw 0 b F) :
    Rev (vick n n le_rfl hb.le le_rfl 0 ⟨le_rfl, hb.le⟩).toMechanism F = 0 := by
  rw [Rev_vick_zero hb hn le_rfl _ hF]
  simp_rw [C_full]; simp

end RMUA
