import RobustMultiUnitAuctions.Theorem2

/-!
# Payments at the worst case (the last claim of Lemma 5), and Theorem 2 as printed

An optimal mechanism earns its revenue bound exactly at `F⋆`, so a buyer who bids the floor has zero utility for almost all rival bids.
The payment identity then gives the average payment of every bid from the average service probabilities.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {lam a : ℝ}

namespace Mechanism

/-- `p̄(t)`: the expected payment of a buyer who bids `t`, averaged over buyers and over rival bids drawn from `F`. -/
noncomputable def avgPay (M : Mechanism n k a 1) (F : Measure ℝ) (t : ℝ) : ℝ :=
  (∑ i, ∫ v, M.p (Function.update v i t) i ∂(iid n F)) / n

/-- If the expected revenue equals the revenue of the normalized mechanism, floor bidders have no utility almost surely. -/
theorem util_floor_ae_zero (M : Mechanism n k a 1) (ha1 : a ≤ 1) (ha0 : 0 ≤ a) {F : Measure ℝ} (hF : IsLaw a 1 F)
    (h : ((M.revR ha1 F : ℝ) : EReal) ≤ Rev M F) (i : Fin n) : ∀ᵐ v ∂(iid n F), M.util v i a = 0 := by
  haveI := hF.prob
  set S : (Fin n → ℝ) → ℝ := fun v => ∑ i, M.p v i
  set N : (Fin n → ℝ) → ℝ := fun v => ∑ i, (M.normalize ha1).p v i
  have hN : Integrable N (iid n F) := integrable_finset_sum _ fun i _ => M.integrable_normalize_p ha1 ha0 hF i
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ => M.meas_p i
  have hSN : ∀ᵐ v ∂(iid n F), S v ≤ N v := by
    filter_upwards [hF.ae_box (n := n)] with v hv
    exact Finset.sum_le_sum fun i _ => M.p_le_normalize ha1 hv i
  have hpos : ∫⁻ v, ENNReal.ofReal (S v) ∂(iid n F) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hN.lintegral_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hSN] with v hv; exact ENNReal.ofReal_le_ofReal hv
  have hneg : ∫⁻ v, ENNReal.ofReal (-S v) ∂(iid n F) ≠ ⊤ := by
    intro hc
    unfold Rev eexp at h
    change _ ≤ ((∫⁻ v, ENNReal.ofReal (S v) ∂(iid n F) : ENNReal) : EReal) - ((∫⁻ v, ENNReal.ofReal (-S v) ∂(iid n F) : ENNReal) : EReal) at h
    rw [hc, EReal.coe_ennreal_top, EReal.sub_top] at h
    exact absurd h (not_le.2 (EReal.bot_lt_coe _))
  have hSi : Integrable S (iid n F) := by
    refine ⟨hSm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have e : ∀ v, ENNReal.ofReal ‖S v‖ ≤ ENNReal.ofReal (S v) + ENNReal.ofReal (-S v) := fun v => by
      rw [Real.norm_eq_abs]
      rcases le_total 0 (S v) with h0 | h0
      · rw [abs_of_nonneg h0]; exact le_self_add
      · rw [abs_of_nonpos h0]; exact le_add_self
    refine lt_of_le_of_lt (lintegral_mono e) ?_
    rw [lintegral_add_left (by fun_prop)]
    exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hpos, lt_top_iff_ne_top.2 hneg⟩
  have h1 : ∫ v, N v ∂(iid n F) ≤ ∫ v, S v ∂(iid n F) := by
    unfold Rev at h
    rw [eexp_of_integrable hSi, EReal.coe_le_coe_iff] at h
    exact h
  have h2 : ∫ v, (N v - S v) ∂(iid n F) = 0 := by
    refine le_antisymm (by rw [integral_sub hN hSi]; linarith) (integral_nonneg_of_ae ?_)
    filter_upwards [hSN] with v hv; exact sub_nonneg.2 hv
  have h3 := (integral_eq_zero_iff_of_nonneg_ae (by filter_upwards [hSN] with v hv; exact sub_nonneg.2 hv) (hN.sub hSi)).1 h2
  filter_upwards [h3, hF.ae_box (n := n)] with v h4 hv
  have h5 : ∑ j, M.util v j a = 0 := by
    have : N v - S v = ∑ j, M.util v j a := by
      simp only [N, S]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by change M.p v j + M.util v j a - M.p v j = _; ring
    rw [← this]; exact h4
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => M.util_floor_nonneg hv ha1 j).1 h5 i (Finset.mem_univ i)

/-- The average payment from the average service, when floor bidders have no utility. -/
theorem avgPay_eq (M : Mechanism n k a 1) {F : Measure ℝ} (hF : IsLaw a 1 F)
    (h : ∀ i, ∀ᵐ v ∂(iid n F), M.util v i a = 0) {t : ℝ} (ht : t ∈ Set.Icc a 1) :
    (∀ i, Integrable (fun v => M.p (Function.update v i t) i) (iid n F)) ∧
    M.avgPay F t = t * M.service F t - ∫ z in a..t, M.service F z := by
  haveI := hF.prob
  have hm : ∀ i, Measurable fun z : (Fin n → ℝ) × ℝ => M.xi z.1 i z.2 := fun i => by
    unfold xi
    refine (M.meas_x i).comp ?_
    exact measurable_pi_iff.2 fun j => by
      by_cases hj : j = i
      · subst hj; simpa using measurable_snd
      · simpa [Function.update_of_ne hj] using (measurable_pi_apply j).comp measurable_fst
  have hb : ∀ i, ∀ᵐ v ∂(iid n F), ∀ z ∈ Set.Icc a 1, |M.xi v i z| ≤ 1 := fun i => by
    filter_upwards [hF.ae_box (n := n)] with v hv z hz
    rw [abs_of_nonneg (M.xi_nonneg hv i hz)]; exact M.xi_le_one hv i hz
  have hx : ∀ i, ∀ z ∈ Set.Icc a 1, Integrable (fun v => M.xi v i z) (iid n F) := fun i z hz =>
    Integrable.of_bound (C := 1) ((hm i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (by filter_upwards [hb i] with v hv; exact hv z hz)
  have hprod : ∀ i, Integrable (fun z : (Fin n → ℝ) × ℝ => M.xi z.1 i z.2) ((iid n F).prod (volume.restrict (Set.Ioc a t))) := fun i => by
    refine Integrable.of_bound (C := 1) (hm i).aestronglyMeasurable ?_
    have h1 : ∀ᵐ z ∂((iid n F).prod (volume.restrict (Set.Ioc a t))), ∀ y ∈ Set.Icc a 1, |M.xi z.1 i y| ≤ 1 :=
      Measure.quasiMeasurePreserving_fst.ae (hb i)
    have h2 : ∀ᵐ z ∂((iid n F).prod (volume.restrict (Set.Ioc a t))), z.2 ∈ Set.Ioc a t :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1, h2] with z h3 h4
    exact h3 _ ⟨h4.1.le, h4.2.trans ht.2⟩
  have hI : ∀ i, Integrable (fun v => ∫ z in a..t, M.xi v i z) (iid n F) := fun i => by
    simp_rw [intervalIntegral.integral_of_le ht.1]; exact (hprod i).integral_prod_left
  have hp : ∀ i, (fun v => M.p (Function.update v i t) i) =ᵐ[iid n F] fun v => t * M.xi v i t - ∫ z in a..t, M.xi v i z := fun i => by
    filter_upwards [h i, hF.ae_box (n := n)] with v h1 hv
    rw [M.payment_identity hv i ht, h1, sub_zero]
  have hsw : ∀ i, ∫ v, (∫ z in a..t, M.xi v i z) ∂(iid n F) = ∫ z in a..t, ∫ v, M.xi v i z ∂(iid n F) := fun i => by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    exact integral_integral_swap (f := fun v z => M.xi v i z) (hprod i)
  refine ⟨fun i => (((hx i t ht).const_mul t).sub (hI i)).congr (hp i).symm, ?_⟩
  have e1 : ∀ i, ∫ v, M.p (Function.update v i t) i ∂(iid n F) =
      t * ∫ v, M.xi v i t ∂(iid n F) - ∫ z in a..t, ∫ v, M.xi v i z ∂(iid n F) := fun i => by
    rw [integral_congr_ae (hp i), integral_sub ((hx i t ht).const_mul t) (hI i), integral_const_mul, hsw]
  have hii : ∀ i ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable (fun z => ∫ v, M.xi v i z ∂(iid n F)) volume a t := fun i _ => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]; exact (hprod i).integral_prod_right
  unfold avgPay service
  simp_rw [e1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, intervalIntegral.integral_div, intervalIntegral.integral_finset_sum hii]
  ring

end Mechanism

variable (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
include hk hkn hlam ha0 ha1

/-- **Lemma 5.** For every optimal mechanism, the average service probability `X(t)` at `F⋆` is (B-6), and the average expected
payment is `p̄(t)=tX(t)-∫_a^t X` for every `t∈[a,1]`. The payments are integrable over rival bids. -/
theorem lemma5 {M : Mechanism n k a 1} (hM : IsOptimal lam univ M) :
    let F := Fstar n k lam a
    let X := M.service F
    let x := xOpt n k lam a
    let u := uOpt n k lam a
    let c := cOpt n k lam a
    (∀ t ∈ Set.Ico a u, X t = 0) ∧
    (∀ t ∈ Set.Ico u 1, X t = Theta n k lam x + lam * I n k ((u - c) / (t - c))) ∧
    X 1 = A n k x / (n * x) ∧
    ∀ t ∈ Set.Icc a 1, (∀ i, Integrable (fun v => M.p (Function.update v i t) i) (iid n F)) ∧
      M.avgPay F t = t * X t - ∫ z in a..t, X z := by
  intro F X x u c
  obtain ⟨h1, h2, h3, -, -⟩ := theorem2 hk hkn hlam ha0 ha1 hM
  refine ⟨h1, h2, h3, fun t ht => ?_⟩
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hF : IsLaw a 1 F := H.isLaw
  obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam ha1
  obtain ⟨-, -, -, -, hlow, -, -, hworst⟩ := theorem1 hk hkn hlam ha0 ha1 hS
  have hV := (hworst M hM).1
  refine M.avgPay_eq hF (fun i => M.util_floor_ae_zero ha1.le ha0 hF ?_ i) ht
  -- the normalized mechanism loses at least `V` at `F⋆`, and `M` loses exactly `V`
  have h4 := hlow (M.normalize ha1.le)
  rw [← hV] at h4
  unfold loss at h4
  rw [M.Rev_normalize ha1.le ha0 hF] at h4
  have h5 : Rev M F ≠ ⊤ := ((M.Rev_le ha1.le ha0 hF).trans_lt (EReal.coe_lt_top _)).ne
  have h6 : Rev M F ≠ ⊥ := by
    intro hc
    unfold loss at hV
    change ((lam * Bench n k F : ℝ) : EReal) - Rev M F = _ at hV
    rw [hc, EReal.coe_sub_bot] at hV
    exact absurd hV (EReal.coe_lt_top _).ne'
  change ((lam * Bench n k F : ℝ) : EReal) - Rev M F ≤ ((lam * Bench n k F : ℝ) : EReal) - ((M.revR ha1.le F : ℝ) : EReal) at h4
  change ((M.revR ha1.le F : ℝ) : EReal) ≤ Rev M F
  lift Rev M F to ℝ using ⟨h5, h6⟩ with r
  rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h4
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **Theorem 2 as printed.** At `F⋆`, for every optimal mechanism, a buyer who bids the floor is served with positive
probability, averaged over buyers, if and only if `a>a̲`, and the expected number of unsold units is positive if and only if `a<a̅`. Both
numbers are the same for every optimal mechanism. If `a>a̲`, standard mechanisms are strictly worse. -/
theorem theorem2_printed :
    (∀ M : Mechanism n k a 1, IsOptimal lam univ M →
      (0 < M.service (Fstar n k lam a) a ↔ aLow n k lam < a) ∧
      (0 < k - M.sales (Fstar n k lam a) ↔ a < aHigh n k lam)) ∧
    (∀ M M' : Mechanism n k a 1, IsOptimal lam univ M → IsOptimal lam univ M' →
      (∀ t ∈ Set.Icc a 1, M.service (Fstar n k lam a) t = M'.service (Fstar n k lam a) t ∧
        M.avgPay (Fstar n k lam a) t = M'.avgPay (Fstar n k lam a) t) ∧
      k - M.sales (Fstar n k lam a) = k - M'.sales (Fstar n k lam a)) ∧
    (aLow n k lam < a → value lam (univ : Set (Mechanism n k a 1)) < value lam (standard n k a 1)) := by
  have hs := slacks (a := a) hk hkn hlam ha1
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨fun M hM => ?_, fun M M' hM hM' => ?_, theorem2_standard hk hkn hlam ha0 ha1⟩
  · obtain ⟨-, -, -, h4, h5⟩ := theorem2 hk hkn hlam ha0 ha1 hM
    rw [h4, h5]
    constructor
    · rw [← not_le (b := aLow n k lam), ← hs.2.2.1]
      exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne hs.1 (Ne.symm h)⟩
    · rw [mul_pos_iff_of_pos_left hn, ← not_le (a := aHigh n k lam), ← hs.2.2.2]
      exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne hs.2.1 (Ne.symm h)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := lemma5 hk hkn hlam ha0 ha1 hM
    obtain ⟨b1, b2, b3, b4⟩ := lemma5 hk hkn hlam ha0 ha1 hM'
    have hX : ∀ t ∈ Set.Icc a 1, M.service (Fstar n k lam a) t = M'.service (Fstar n k lam a) t := fun t ht => by
      rcases lt_or_ge t (uOpt n k lam a) with h | h
      · rw [a1 t ⟨ht.1, h⟩, b1 t ⟨ht.1, h⟩]
      rcases ht.2.eq_or_lt with h' | h'
      · rw [h', a3, b3]
      · rw [a2 t ⟨h, h'⟩, b2 t ⟨h, h'⟩]
    refine ⟨fun t ht => ⟨hX t ht, ?_⟩, ?_⟩
    · rw [(a4 t ht).2, (b4 t ht).2, hX t ht]
      congr 1
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le ht.1] at hz
      exact hX z ⟨hz.1, hz.2.trans ht.2⟩
    · rw [(theorem2 hk hkn hlam ha0 ha1 hM).2.2.2.2, (theorem2 hk hkn hlam ha0 ha1 hM').2.2.2.2]

end RMUA
