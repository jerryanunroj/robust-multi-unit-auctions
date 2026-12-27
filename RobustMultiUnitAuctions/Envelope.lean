import RobustMultiUnitAuctions.Model

/-!
# The payment identity (B-1) and normalization of floor utilities
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a b : ℝ}

/-- A function whose increments are dominated by `(t-z)(ξ(t)-ξ(z))` is constant. -/
theorem const_of_increment_le {H ξ : ℝ → ℝ}
    (h : ∀ z ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, z ≤ t → |H t - H z| ≤ (t - z) * (ξ t - ξ z))
    {t : ℝ} (ht : t ∈ Set.Icc a b) : H t = H a := by
  have hat : a ≤ t := ht.1
  have key : ∀ N : ℕ, |H t - H a| ≤ (t - a) * (ξ t - ξ a) / (N + 1) := by
    intro N
    have hN : (0 : ℝ) < N + 1 := by positivity
    set δ := (t - a) / (N + 1) with hδ
    have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hN.le
    let y : ℕ → ℝ := fun i => a + i * δ
    have hy : ∀ i ≤ N + 1, y i ∈ Set.Icc a b := by
      intro i hi
      have h1 : (i : ℝ) ≤ N + 1 := by exact_mod_cast hi
      have h2 : (i : ℝ) * δ ≤ t - a := by
        calc (i : ℝ) * δ ≤ (N + 1) * δ := mul_le_mul_of_nonneg_right h1 hδ0
          _ = t - a := by rw [hδ]; field_simp
      have h3 : 0 ≤ (i : ℝ) * δ := by positivity
      exact ⟨by simp only [y]; linarith, by simp only [y]; linarith [ht.2]⟩
    have hstep : ∀ m ≤ N + 1, |H (y m) - H (y 0)| ≤ δ * (ξ (y m) - ξ (y 0)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        have h1 := h (y m) (hy m (by omega)) (y (m + 1)) (hy (m + 1) hm)
          (by simp only [y]; push_cast; linarith)
        have h2 : y (m + 1) - y m = δ := by simp only [y]; push_cast; ring
        rw [h2] at h1
        have h3 := abs_add_le (H (y (m + 1)) - H (y m)) (H (y m) - H (y 0))
        rw [sub_add_sub_cancel] at h3
        linarith [ih (by omega)]
    have h0 : y 0 = a := by simp [y]
    have h1 : y (N + 1) = t := by simp only [y, hδ]; push_cast; field_simp; ring
    have := hstep (N + 1) le_rfl
    rw [h0, h1] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hδ]; ring
  have hlim : Filter.Tendsto (fun N : ℕ => (t - a) * (ξ t - ξ a) / ((N : ℝ) + 1)) Filter.atTop
      (nhds 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat ((t - a) * (ξ t - ξ a))).comp
      (Filter.tendsto_add_atTop_nat 1)
    exact this.congr fun N => by simp
  have := ge_of_tendsto' hlim key
  have h2 : H t - H a = 0 := abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  linarith

namespace Mechanism
variable (M : Mechanism n k a b)

/-- `ξ(t)=x_i(t,w)` for the rivals' reports in `v`. -/
def xi (v : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ := M.x (Function.update v i t) i

/-- `U(t)=tξ(t)-p_i(t,w)`. -/
def util (v : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  t * M.xi v i t - M.p (Function.update v i t) i

variable {v : Fin n → ℝ}

theorem xi_self (v : Fin n → ℝ) (i : Fin n) : M.xi v i (v i) = M.x v i := by
  unfold xi; rw [Function.update_eq_self]

theorem xi_update (v : Fin n → ℝ) (i : Fin n) (z : ℝ) :
    M.xi (Function.update v i z) i = M.xi v i := by
  ext t; simp [xi, Function.update_idem]

theorem xi_nonneg (hv : v ∈ box n a b) (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    0 ≤ M.xi v i t := M.x_nonneg _ (box_update hv i ht) i

theorem xi_le_one (hv : v ∈ box n a b) (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    M.xi v i t ≤ 1 := M.x_le_one _ (box_update hv i ht) i

/-- The two incentive constraints. -/
theorem util_sub (hv : v ∈ box n a b) (i : Fin n) {t z : ℝ} (ht : t ∈ Set.Icc a b)
    (hz : z ∈ Set.Icc a b) : (t - z) * M.xi v i z ≤ M.util v i t - M.util v i z := by
  have := M.ic _ (box_update hv i ht) i z hz
  simp only [Function.update_idem, Function.update_self] at this
  unfold util xi at *
  linarith

/-- Monotonicity of the allocation in the own report. -/
theorem xi_mono (hv : v ∈ box n a b) (i : Fin n) : MonotoneOn (M.xi v i) (Set.Icc a b) := by
  intro z hz t ht hzt
  rcases hzt.eq_or_lt with rfl | h
  · exact le_rfl
  · have h1 := M.util_sub hv i ht hz
    have h2 := M.util_sub hv i hz ht
    have h3 : 0 ≤ (t - z) * (M.xi v i t - M.xi v i z) := by linarith
    have := (mul_nonneg_iff_of_pos_left (sub_pos.2 h)).1 h3
    linarith

theorem xi_intervalIntegrable (hv : v ∈ box n a b) (i : Fin n) {z t : ℝ} (hz : z ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) : IntervalIntegrable (M.xi v i) volume z t :=
  ((M.xi_mono hv i).mono (Set.ordConnected_Icc.uIcc_subset hz ht)).intervalIntegrable

/-- The payment identity (B-1). -/
theorem payment_identity (hv : v ∈ box n a b) (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    M.p (Function.update v i t) i =
      t * M.xi v i t - (∫ z in a..t, M.xi v i z) - M.util v i a := by
  have hab : a ≤ b := ht.1.trans ht.2
  have ha' : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have := const_of_increment_le (a := a) (b := b)
    (H := fun t => M.util v i t - ∫ z in a..t, M.xi v i z) (ξ := M.xi v i) ?_ ht
  · simp only [intervalIntegral.integral_same, sub_zero] at this
    unfold util at this ⊢; linarith
  · intro z hz t ht hzt
    have h1 := M.util_sub hv i ht hz
    have h2 := M.util_sub hv i hz ht
    have h3 : (∫ y in a..t, M.xi v i y) - ∫ y in a..z, M.xi v i y = ∫ y in z..t, M.xi v i y :=
      intervalIntegral.integral_interval_sub_left (M.xi_intervalIntegrable hv i ha' ht)
        (M.xi_intervalIntegrable hv i ha' hz)
    have hsub : ∀ y ∈ Set.Icc z t, y ∈ Set.Icc a b := fun y hy => ⟨hz.1.trans hy.1, hy.2.trans ht.2⟩
    have h4 : (t - z) * M.xi v i z ≤ ∫ y in z..t, M.xi v i y := by
      have := intervalIntegral.integral_mono_on hzt (intervalIntegrable_const (c := M.xi v i z))
        (M.xi_intervalIntegrable hv i hz ht) fun y hy => M.xi_mono hv i hz (hsub y hy) hy.1
      simpa using this
    have h5 : ∫ y in z..t, M.xi v i y ≤ (t - z) * M.xi v i t := by
      have := intervalIntegral.integral_mono_on hzt (M.xi_intervalIntegrable hv i hz ht)
        (intervalIntegrable_const (c := M.xi v i t)) fun y hy => M.xi_mono hv i (hsub y hy) ht hy.2
      simpa using this
    rw [show M.util v i t - (∫ y in a..t, M.xi v i y) - (M.util v i z - ∫ y in a..z, M.xi v i y) =
      (M.util v i t - M.util v i z) - ((∫ y in a..t, M.xi v i y) - ∫ y in a..z, M.xi v i y) by ring,
      h3, abs_le]
    constructor <;> nlinarith

theorem util_floor_nonneg (hv : v ∈ box n a b) (hab : a ≤ b) (i : Fin n) : 0 ≤ M.util v i a := by
  have := M.ir _ (box_update hv i (z := a) ⟨le_rfl, hab⟩) i
  simpa [util, xi] using this

theorem measurable_update_const (i : Fin n) (z : ℝ) :
    Measurable fun v : Fin n → ℝ => Function.update v i z := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j = i
  · subst h; simp
  · simp only [Function.update_of_ne h]; fun_prop

/-- Raise every payment by the buyer's utility at the floor. This keeps the allocation, DSIC and IR,
and makes the floor utility zero. -/
noncomputable def normalize (hab : a ≤ b) : Mechanism n k a b where
  x := M.x
  p v i := M.p v i + M.util v i a
  meas_x := M.meas_x
  meas_p i := by
    refine (M.meas_p i).add ?_
    unfold util xi
    exact (((M.meas_x i).comp (measurable_update_const i a)).const_mul a).sub
      ((M.meas_p i).comp (measurable_update_const i a))
  x_nonneg := M.x_nonneg
  x_le_one := M.x_le_one
  feasible := M.feasible
  ic v hv i z hz := by
    have := M.ic v hv i z hz
    have e : M.util (Function.update v i z) i a = M.util v i a := by
      simp [util, xi, Function.update_idem]
    rw [e]; linarith
  ir v hv i := by
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have h1 := M.util_sub hv i (hv i) ha
    have h2 : M.util v i (v i) = v i * M.x v i - M.p v i := by
      simp [util, xi]
    have h3 : 0 ≤ (v i - a) * M.xi v i a :=
      mul_nonneg (by linarith [(hv i).1]) (M.xi_nonneg hv i ha)
    linarith

variable (hab : a ≤ b)

@[simp] theorem normalize_x : (M.normalize hab).x = M.x := rfl
@[simp] theorem normalize_xi : (M.normalize hab).xi = M.xi := rfl

theorem normalize_util_floor (v : Fin n → ℝ) (i : Fin n) : (M.normalize hab).util v i a = 0 := by
  simp [util, xi, normalize, Function.update_idem]

theorem normalize_isStandard (h : M.IsStandard) : (M.normalize hab).IsStandard := h

theorem p_le_normalize (hv : v ∈ box n a b) (i : Fin n) : M.p v i ≤ (M.normalize hab).p v i := by
  have := M.util_floor_nonneg hv hab i
  simp only [normalize]; linarith

/-- Payments of a normalized mechanism are determined by the allocation. -/
theorem normalize_p (hv : v ∈ box n a b) (i : Fin n) :
    (M.normalize hab).p v i = v i * M.x v i - ∫ z in a..(v i), M.xi v i z := by
  have := (M.normalize hab).payment_identity hv i (hv i)
  rw [normalize_util_floor, sub_zero, normalize_xi, Function.update_eq_self, xi_self] at this
  exact this

theorem normalize_p_mem (ha : 0 ≤ a) (hv : v ∈ box n a b) (i : Fin n) :
    (M.normalize hab).p v i ∈ Set.Icc 0 b := by
  have haI : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hsub : ∀ y ∈ Set.Icc a (v i), y ∈ Set.Icc a b := fun y hy => ⟨hy.1, hy.2.trans (hv i).2⟩
  rw [M.normalize_p hab hv i]
  have h1 : 0 ≤ ∫ z in a..(v i), M.xi v i z :=
    intervalIntegral.integral_nonneg (hv i).1 fun y hy => M.xi_nonneg hv i (hsub y hy)
  have h2 : ∫ z in a..(v i), M.xi v i z ≤ (v i - a) * M.x v i := by
    have := intervalIntegral.integral_mono_on (hv i).1 (M.xi_intervalIntegrable hv i haI (hv i))
      (intervalIntegrable_const (c := M.xi v i (v i)))
      fun y hy => M.xi_mono hv i (hsub y hy) (hv i) hy.2
    simpa [xi_self] using this
  have h3 := M.x_nonneg v hv i
  have h4 := M.x_le_one v hv i
  have h5 : 0 ≤ v i := ha.trans (hv i).1
  constructor
  · nlinarith
  · nlinarith [(hv i).2, mul_le_mul_of_nonneg_left h4 h5]

/-- Expected revenue of a mechanism with zero floor utilities, as a real number. -/
noncomputable def revR (F : Measure ℝ) : ℝ := ∫ v, ∑ i, (M.normalize hab).p v i ∂(iid n F)

theorem integrable_normalize_p (ha : 0 ≤ a) {F : Measure ℝ} (hF : IsLaw a b F) (i : Fin n) :
    Integrable (fun v => (M.normalize hab).p v i) (iid n F) := by
  haveI := hF.prob
  refine Integrable.of_bound (C := b) ((M.normalize hab).meas_p i).aestronglyMeasurable ?_
  filter_upwards [hF.ae_box (n := n)] with v hv
  have := M.normalize_p_mem hab ha hv i
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

theorem Rev_normalize (ha : 0 ≤ a) {F : Measure ℝ} (hF : IsLaw a b F) :
    Rev (M.normalize hab) F = (M.revR hab F : ℝ) :=
  eexp_of_integrable (integrable_finset_sum _ fun i _ => M.integrable_normalize_p hab ha hF i)

/-- Revenue is at most that of the normalized mechanism, even when payments are not integrable. -/
theorem Rev_le (ha : 0 ≤ a) {F : Measure ℝ} (hF : IsLaw a b F) : Rev M F ≤ (M.revR hab F : ℝ) := by
  rw [← M.Rev_normalize hab ha hF]
  exact eexp_mono_ae (hF.ae_box.mono fun v hv => Finset.sum_le_sum fun i _ =>
    M.p_le_normalize hab hv i)

theorem loss_normalize (ha : 0 ≤ a) (lam : ℝ) {F : Measure ℝ} (hF : IsLaw a b F) :
    loss lam (M.normalize hab) F = ((lam * Bench n k F - M.revR hab F : ℝ) : EReal) := by
  unfold loss; rw [M.Rev_normalize hab ha hF, EReal.coe_sub]

/-- The loss is at least a real number determined by the allocation rule. -/
theorem le_loss (ha : 0 ≤ a) (lam : ℝ) {F : Measure ℝ} (hF : IsLaw a b F) :
    ((lam * Bench n k F - M.revR hab F : ℝ) : EReal) ≤ loss lam M F := by
  unfold loss
  rw [EReal.coe_sub]
  exact EReal.sub_le_sub le_rfl (M.Rev_le hab ha hF)

end Mechanism
end RMUA
