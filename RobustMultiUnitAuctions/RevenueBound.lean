import RobustMultiUnitAuctions.EqualRevenue

/-!
# Lemma 1: the revenue bound against a shifted equal-revenue law
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a x c : ℝ}

namespace Mechanism
variable {a b : ℝ} (M : Mechanism n k a b)

theorem measurable_xi_joint (i : Fin n) :
    Measurable fun z : (Fin n → ℝ) × ℝ => M.xi z.1 i z.2 := by
  refine (M.meas_x i).comp (measurable_pi_lambda _ fun j => ?_)
  by_cases h : j = i
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]; fun_prop

theorem measurable_xi (v : Fin n → ℝ) (i : Fin n) : Measurable (M.xi v i) :=
  (M.measurable_xi_joint i).comp (measurable_const.prodMk measurable_id)

theorem measurable_xi_left (i : Fin n) (t : ℝ) : Measurable fun v => M.xi v i t :=
  (M.measurable_xi_joint i).comp (measurable_id.prodMk measurable_const)

theorem abs_xi_le_one {v : Fin n → ℝ} (hv : v ∈ box n a b) (i : Fin n) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : |M.xi v i t| ≤ 1 := by
  rw [abs_of_nonneg (M.xi_nonneg hv i ht)]; exact M.xi_le_one hv i ht

theorem integrable_x {F : Measure ℝ} (hF : IsLaw a b F) (i : Fin n) :
    Integrable (fun v => M.x v i) (iid n F) := by
  haveI := hF.prob
  refine Integrable.of_bound (C := 1) (M.meas_x i).aestronglyMeasurable ?_
  filter_upwards [hF.ae_box (n := n)] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (M.x_nonneg v hv i)]; exact M.x_le_one v hv i

theorem integrable_xi_left {F : Measure ℝ} (hF : IsLaw a b F) (i : Fin n) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : Integrable (fun v => M.xi v i t) (iid n F) := by
  haveI := hF.prob
  refine Integrable.of_bound (C := 1) (M.measurable_xi_left i t).aestronglyMeasurable ?_
  filter_upwards [hF.ae_box (n := n)] with v hv using M.abs_xi_le_one hv i ht

/-- `∫_p^q ξ(z)dz` is integrable over the rivals. -/
theorem integrable_integral_xi {F : Measure ℝ} (hF : IsLaw a b F) (i : Fin n) {p q : ℝ}
    (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hpq : p ≤ q) :
    Integrable (fun v => ∫ z in p..q, M.xi v i z) (iid n F) := by
  haveI := hF.prob
  refine Integrable.of_bound (C := 1 * |q - p|) ?_ ?_
  · simp_rw [intervalIntegral.integral_of_le hpq]
    exact ((M.measurable_xi_joint i).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · filter_upwards [hF.ae_box (n := n)] with v hv
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => ?_
    rw [uIoc_of_le hpq] at hz
    exact M.abs_xi_le_one hv i ⟨hp.1.trans hz.1.le, hz.2.trans hq.2⟩

/-- Averaging `ξ` over an own value drawn from `F` gives the expected allocation. -/
theorem integral_xi_eq {F : Measure ℝ} (hF : IsLaw a b F) (i : Fin n) :
    ∫ v, (∫ t, M.xi v i t ∂F) ∂(iid n F) = ∫ v, M.x v i ∂(iid n F) := by
  haveI := hF.prob
  exact (integral_update F (M.integrable_x hF i) i).symm

/-- Expected number of units sold. -/
noncomputable def sales (F : Measure ℝ) : ℝ := ∫ v, ∑ i, M.x v i ∂(iid n F)

/-- Expected number of units sold to buyers with value one. -/
noncomputable def salesOne (F : Measure ℝ) : ℝ :=
  ∫ v, ∑ i, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (v i) * M.x v i ∂(iid n F)

theorem sales_le {F : Measure ℝ} (hF : IsLaw a b F) : M.sales F ≤ k := by
  haveI := hF.prob
  have : ∫ v, ∑ i, M.x v i ∂(iid n F) ≤ ∫ _v, (k : ℝ) ∂(iid n F) :=
    integral_mono_ae (integrable_finset_sum _ fun i _ => M.integrable_x hF i)
      (integrable_const _) (hF.ae_box.mono fun v hv => M.feasible v hv)
  simpa [sales] using this

theorem sales_nonneg {F : Measure ℝ} (hF : IsLaw a b F) : 0 ≤ M.sales F := by
  haveI := hF.prob
  exact integral_nonneg_of_ae (hF.ae_box.mono fun v hv =>
    Finset.sum_nonneg fun i _ => M.x_nonneg v hv i)

theorem integrable_ind_x {F : Measure ℝ} (hF : IsLaw a b F) (i : Fin n) :
    Integrable (fun v => ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (v i) * M.x v i) (iid n F) := by
  haveI := hF.prob
  refine Integrable.of_bound (C := 1) (((measurable_const.indicator
    (measurableSet_singleton 1)).comp (measurable_pi_apply i)).mul (M.meas_x i)).aestronglyMeasurable ?_
  filter_upwards [hF.ae_box (n := n)] with v hv
  rw [norm_mul, Real.norm_eq_abs (M.x v i), abs_of_nonneg (M.x_nonneg v hv i)]
  have h1 := M.x_le_one v hv i
  have h2 := M.x_nonneg v hv i
  by_cases h : v i = 1 <;> simp [Set.indicator, h, h1]

/-- Capacity bounds the sales to buyers with value one. -/
theorem salesOne_le {F : Measure ℝ} (hF : IsLaw a b F) : M.salesOne F ≤ A n k (F.real {1}) := by
  haveI := hF.prob
  unfold salesOne A
  rw [← integral_cnt F (measurableSet_singleton 1) (fun j => ((min j k : ℕ) : ℝ))]
  refine integral_mono_ae (integrable_finset_sum _ fun i _ => M.integrable_ind_x hF i)
    (integrable_comp_cnt F (measurableSet_singleton 1) (fun j => ((min j k : ℕ) : ℝ))) (hF.ae_box.mono fun v hv => ?_)
  beta_reduce
  push_cast
  refine le_min ?_ ?_
  · rw [cnt_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_of_le_one_right ?_ (M.x_le_one v hv i)
    by_cases h : v i = 1 <;> simp [Set.indicator, h]
  · refine (Finset.sum_le_sum fun i _ => ?_).trans (M.feasible v hv)
    refine mul_le_of_le_one_left (M.x_nonneg v hv i) ?_
    by_cases h : v i = 1 <;> simp [Set.indicator, h]

/-- Exact revenue of a mechanism with zero floor utilities against a shifted equal-revenue law. -/
theorem revR_erLaw (M : Mechanism n k a 1) (ha0 : 0 ≤ a) (hx : 0 < x) (hx1 : x ≤ 1) (hc : c < 1)
    (ha : a ≤ erU x c) (ha1 : a ≤ 1) :
    M.revR ha1 (erLaw x c) = c * M.sales (erLaw x c) + (1 - c) * M.salesOne (erLaw x c)
      - ∑ i, ∫ v, (∫ t in a..(erU x c), M.xi v i t) ∂(iid n (erLaw x c)) := by
  have hF := isLaw_erLaw hx hx1 hc ha
  haveI := hF.prob
  have hu := erU_le_one (c := c) hx1 hc
  set F := erLaw x c with hFdef
  have h1I : (1 : ℝ) ∈ Set.Icc a 1 := ⟨ha1, le_rfl⟩
  have key : ∀ i, ∫ v, (M.normalize ha1).p v i ∂(iid n F) =
      c * ∫ v, M.x v i ∂(iid n F) + (1 - c) * ∫ v, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (v i) *
        M.x v i ∂(iid n F) - ∫ v, (∫ t in a..(erU x c), M.xi v i t) ∂(iid n F) := by
    intro i
    have h1 : ∫ v, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (v i) * M.x v i ∂(iid n F) =
        ∫ v, x * M.xi v i 1 ∂(iid n F) := by
      rw [integral_update F (M.integrable_ind_x hF i) i]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [Function.update_self]
      have : ∀ t, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * M.x (Function.update v i t) i =
          ({1} : Set ℝ).indicator (fun _ => M.xi v i 1) t := by
        intro t; by_cases h : t = 1
        · subst h; simp [xi]
        · simp [Set.indicator, h]
      simp_rw [this]
      rw [integral_indicator_const _ (measurableSet_singleton 1), hFdef, erLaw_atom hx hx1 hc,
        smul_eq_mul]
    rw [h1, integral_update F (M.integrable_normalize_p ha1 ha0 hF i) i, ← M.integral_xi_eq hF i,
      ← integral_const_mul, ← integral_const_mul, ← integral_add, ← integral_sub]
    · refine integral_congr_ae (hF.ae_box.mono fun v hv => ?_)
      have h2 : ∀ᵐ t ∂F, (M.normalize ha1).p (Function.update v i t) i =
          t * M.xi v i t - ∫ z in a..t, M.xi v i z := by
        filter_upwards [hF.ae_mem] with t ht
        have := M.normalize_p ha1 (box_update hv i ht) i
        rw [Function.update_self, M.xi_update] at this
        exact this
      simp only
      rw [integral_congr_ae h2, hFdef, identity_erLaw hx hx1 hc ha (M.measurable_xi v i)
        (fun z hz => M.abs_xi_le_one hv i hz)]
      ring
    · refine Integrable.add ?_ ?_
      · refine Integrable.const_mul ?_ _
        have mp := measurePreserving_update F i
        exact (mp.integrable_comp_of_integrable (M.integrable_x hF i)).integral_prod_right
      · exact ((M.integrable_xi_left hF i h1I).const_mul _).const_mul _
    · exact M.integrable_integral_xi hF i ⟨le_rfl, ha1⟩ ⟨ha, hu⟩ ha
    · refine Integrable.const_mul ?_ _
      have mp := measurePreserving_update F i
      exact (mp.integrable_comp_of_integrable (M.integrable_x hF i)).integral_prod_right
    · exact ((M.integrable_xi_left hF i h1I).const_mul _).const_mul _
  unfold revR sales salesOne
  rw [integral_finset_sum _ fun i _ => M.integrable_normalize_p ha1 ha0 hF i,
    integral_finset_sum _ fun i _ => M.integrable_x hF i,
    integral_finset_sum _ fun i _ => M.integrable_ind_x hF i, Finset.sum_congr rfl fun i _ => key i,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem integral_low_nonneg (M : Mechanism n k a 1) (hx : 0 < x) (hx1 : x ≤ 1) (hc : c < 1)
    (ha : a ≤ erU x c) (i : Fin n) :
    0 ≤ ∫ v, (∫ t in a..(erU x c), M.xi v i t) ∂(iid n (erLaw x c)) := by
  have hF := isLaw_erLaw hx hx1 hc ha
  haveI := hF.prob
  refine integral_nonneg_of_ae (hF.ae_box.mono fun v hv => ?_)
  exact intervalIntegral.integral_nonneg ha fun t ht =>
    M.xi_nonneg hv i ⟨ht.1, ht.2.trans (erU_le_one hx1 hc)⟩

theorem revR_erLaw_le (M : Mechanism n k a 1) (ha0 : 0 ≤ a) (hx : 0 < x) (hx1 : x ≤ 1)
    (hc : c < 1) (ha : a ≤ erU x c) (ha1 : a ≤ 1) :
    M.revR ha1 (erLaw x c) ≤ c * M.sales (erLaw x c) + (1 - c) * A n k x := by
  have h1 := M.revR_erLaw ha0 hx hx1 hc ha ha1
  have h2 := M.salesOne_le (isLaw_erLaw hx hx1 hc ha)
  rw [erLaw_atom hx hx1 hc] at h2
  have h3 : 0 ≤ ∑ i, ∫ v, (∫ t in a..(erU x c), M.xi v i t) ∂(iid n (erLaw x c)) :=
    Finset.sum_nonneg fun i _ => M.integral_low_nonneg hx hx1 hc ha i
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hc).le
  linarith

/-- **Lemma 1 (revenue bound).** The bound (5) for every mechanism in `𝓜`, with no
integrability assumption on payments. The first-best claim is `Bench_erLaw`. -/
theorem lemma1_revenue_bound (M : Mechanism n k a 1) (ha0 : 0 ≤ a) (hx : 0 < x) (hx1 : x ≤ 1)
    (hc : c < 1) (ha : a ≤ erU x c) :
    Rev M (erLaw x c) ≤ ((c * M.sales (erLaw x c) + (1 - c) * A n k x : ℝ) : EReal) := by
  have ha1 : a ≤ 1 := ha.trans (erU_le_one hx1 hc)
  exact (M.Rev_le ha1 ha0 (isLaw_erLaw hx hx1 hc ha)).trans
    (EReal.coe_le_coe_iff.2 (M.revR_erLaw_le ha0 hx hx1 hc ha ha1))

end Mechanism

/-- The bound `Ψ` of Section 4.1 for general `(x,c)`: a lower bound on the loss of every mechanism. -/
noncomputable def psi (n k : ℕ) (lam x c : ℝ) : ℝ :=
  (lam - 1) * c * k + (1 - c) * (lam * W n k x - A n k x)

/-- The lower bound `Ψ` of Section 4.1, for every seller. -/
theorem psi_le_loss (M : Mechanism n k a 1) (hkn : k ≤ n) (ha0 : 0 ≤ a) (hx : 0 < x) (hx1 : x ≤ 1)
    (hc0 : 0 ≤ c) (hc : c < 1) (ha : a ≤ erU x c) (lam : ℝ) :
    ((psi n k lam x c : ℝ) : EReal) ≤ loss lam M (erLaw x c) := by
  have ha1 : a ≤ 1 := ha.trans (erU_le_one hx1 hc)
  have hF := isLaw_erLaw hx hx1 hc ha
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (M.le_loss ha1 ha0 lam hF)
  have h1 := M.revR_erLaw_le ha0 hx hx1 hc ha ha1
  have h2 := mul_le_mul_of_nonneg_left (M.sales_le hF) hc0
  rw [Bench_erLaw hx hx1 hc hkn ha]
  unfold psi; nlinarith

end RMUA
