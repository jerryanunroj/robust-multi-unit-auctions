import RobustMultiUnitAuctions.Perturb

/-!
# Theorem 2: what every optimal mechanism must do
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b x c lam : ℝ}

/-! ### Regularity of the service probability -/

namespace Mechanism
variable (M : Mechanism n k a 1) {F : Measure ℝ}

theorem measurable_service (F : Measure ℝ) [IsProbabilityMeasure F] : Measurable (M.service F) := by
  unfold service
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
  exact ((M.measurable_xi_joint i).stronglyMeasurable.integral_prod_left').measurable

theorem service_nonneg (hF : IsLaw a 1 F) {t : ℝ} (ht : t ∈ Set.Icc a 1) : 0 ≤ M.service F t :=
  div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg_of_ae
    (hF.ae_box.mono fun _ hv => M.xi_nonneg hv i ht)) (Nat.cast_nonneg n)

theorem service_mono (hF : IsLaw a 1 F) : MonotoneOn (M.service F) (Set.Icc a 1) := by
  intro s hs t ht hst
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg n)
  exact integral_mono_ae (M.integrable_xi_left hF i hs) (M.integrable_xi_left hF i ht)
    (hF.ae_box.mono fun v hv => M.xi_mono hv i hs ht hst)

theorem service_le_one (hF : IsLaw a 1 F) {t : ℝ} (ht : t ∈ Set.Icc a 1) : M.service F t ≤ 1 := by
  haveI := hF.prob
  unfold service
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  rw [div_le_one (by exact_mod_cast h)]
  calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have : ∫ v, M.xi v i t ∂(iid n F) ≤ ∫ _v, (1 : ℝ) ∂(iid n F) :=
          integral_mono_ae (M.integrable_xi_left hF i ht) (integrable_const _)
            (hF.ae_box.mono fun v hv => M.xi_le_one hv i ht)
        simpa using this
    _ = n := by simp

theorem abs_service_le (hF : IsLaw a 1 F) {t : ℝ} (ht : t ∈ Set.Icc a 1) : |M.service F t| ≤ 1 := by
  rw [abs_of_nonneg (M.service_nonneg hF ht)]; exact M.service_le_one hF ht

/-- Expected sales are `n` times the average service probability. -/
theorem sales_eq_service (hF : IsLaw a 1 F) (hn : 0 < n) :
    M.sales F = n * ∫ t, M.service F t ∂F := by
  haveI := hF.prob
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hint : ∀ i, Integrable (fun p : (Fin n → ℝ) × ℝ => M.xi p.1 i p.2) ((iid n F).prod F) := by
    intro i
    refine Integrable.of_bound (M.measurable_xi_joint i).aestronglyMeasurable 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hF.ae_box (n := n)),
      Measure.quasiMeasurePreserving_snd.ae hF.ae_mem] with p h1 h2
    exact M.abs_xi_le_one h1 i h2
  unfold sales service
  rw [integral_finset_sum _ fun i _ => M.integrable_x hF i, integral_div,
    integral_finset_sum _ fun i _ => (hint i).integral_prod_right]
  field_simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← M.integral_xi_eq hF i]
  exact integral_integral_swap (hint i)

/-- Expected sales to buyers of value one are `n P(v=1) X(1)`. -/
theorem salesOne_eq_service (hF : IsLaw a 1 F) (hn : 0 < n) :
    M.salesOne F = n * (F.real {1} * M.service F 1) := by
  haveI := hF.prob
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold salesOne service
  rw [integral_finset_sum _ fun i _ => M.integrable_ind_x hF i]
  field_simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_update F (M.integrable_ind_x hF i) i, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Function.update_self]
  have : ∀ t, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * M.x (Function.update v i t) i =
      ({1} : Set ℝ).indicator (fun _ => M.xi v i 1) t := by
    intro t; by_cases h : t = 1
    · subst h; simp [xi]
    · simp [Set.indicator, h]
  simp_rw [this]
  rw [integral_indicator_const _ (measurableSet_singleton 1), smul_eq_mul]

end Mechanism

/-! ### Null sets of the equal-revenue law -/

/-- An `F⋆`-almost sure property holds at the atom and Lebesgue-almost everywhere on `(u,1)`. -/
theorem ae_erLaw_imp (hx : 0 < x) (hc : c < 1) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(erLaw x c), p t) :
    p 1 ∧ ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)), p t := by
  unfold erLaw at h
  rw [ae_add_measure_iff] at h
  constructor
  · have h1 := h.1
    have h2 : (ENNReal.ofReal x • Measure.dirac (1 : ℝ)) {t | ¬ p t} = 0 := h1
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h2
    have h3 : ∀ᵐ t ∂(Measure.dirac (1 : ℝ)), p t :=
      h2.resolve_left (by simpa using hx)
    rw [ae_dirac_eq] at h3
    exact h3
  · have h2 := h.2
    rw [ae_withDensity_iff (by fun_prop)] at h2
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with t h3 ht
    refine h3 ?_
    have : 0 < (1 - c) * x / (t - c) ^ 2 := dens_pos hx hc ht.1.le
    simpa using this

/-! ### Evaluating the first variation -/

section eval
variable (hk : 1 ≤ k) (hkn : k < n) (hx : 0 < x) (hx1 : x < 1) (hc : c < 1) (ha : a ≤ erU x c)
include hk hkn hx hx1 hc ha

omit hk in
theorem integral_D_tail : ∫ z in a..1, D n k (tail (erLaw x c) z) * tail (erLaw x c) z =
    (1 - c) * x * I n k x := by
  have hF := isLaw_erLaw hx hx1.le hc ha
  haveI := hF.prob
  have hu := erU_le_one (c := c) hx1.le hc
  have h1c : (1 - c) ≠ 0 := (sub_pos.2 hc).ne'
  have hii : ∀ p q, IntervalIntegrable (fun z => D n k (tail (erLaw x c) z) * tail (erLaw x c) z)
      volume p q := fun p q =>
    intervalIntegrable_comp_tail (erLaw x c) (g := fun q => D n k q * q)
      (continuous_D.mul continuous_id) p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii a (erU x c)) (hii (erU x c) 1)]
  have e1 : ∫ z in a..(erU x c), D n k (tail (erLaw x c) z) * tail (erLaw x c) z = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0)]
    · simp
    · rw [uIoc_of_le ha]
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
      rw [tail_erLaw_low hx hx1.le hc ht.2 (lt_of_le_of_ne (ht.2.trans hu) ht1), D_one hkn, zero_mul]
  have e2 : ∫ z in (erU x c)..1, D n k (tail (erLaw x c) z) * tail (erLaw x c) z =
      ∫ z in (erU x c)..1, D n k (qs x c z) * qs x c z := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hu]
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
    rw [tail_erLaw_high hx hx1.le hc ht.1.le (lt_of_le_of_ne ht.2 ht1), qs]
  have hq0 : ∀ t ∈ Set.uIcc (erU x c) 1, 0 < qs x c t := fun t ht => by
    rw [uIcc_of_le hu] at ht; exact qs_pos hx hc ht.1
  have e3 : ∫ z in (erU x c)..1, D n k (qs x c z) * qs x c z =
      (1 - c) * x * I n k (qs x c 1) - (1 - c) * x * I n k (qs x c (erU x c)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (1 - c) * x * I n k (qs x c t)) (fun t ht => ?_) ?_
    · have h0 := hq0 t ht
      rw [uIcc_of_le hu] at ht
      have htc : t - c ≠ 0 := (sub_pos.2 ((c_lt_erU hx hc).trans_le ht.1)).ne'
      refine (((hasDerivAt_I h0).comp t (hasDerivAt_qs hx hc ht.1)).const_mul _).congr_deriv ?_
      have h3 : (1 - c) * x = qs x c t * (t - c) := by unfold qs; field_simp
      rw [h3]; field_simp
    · refine ContinuousOn.intervalIntegrable ?_
      have : ContinuousOn (qs x c) (Set.uIcc (erU x c) 1) :=
        (continuousOn_qs hx hc).mono fun t ht => by rw [uIcc_of_le hu] at ht; exact ht.1
      exact (continuous_D.comp_continuousOn this).mul this
  rw [e1, e2, e3, qs_u hx hc, qs_one hc, I_one]; ring

omit hk in
theorem dBench_erLaw {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a 1) :
    dBench n k a 1 (erLaw x c) t₀ =
      (∫ z in a..t₀, D n k (tail (erLaw x c) z)) - (1 - c) * x * I n k x := by
  have hF := isLaw_erLaw hx hx1.le hc ha
  haveI := hF.prob
  have i0 := fun p q => intervalIntegrable_comp_tail (erLaw x c) (continuous_D (n := n) (k := k)) p q
  have i1 : IntervalIntegrable (fun z => D n k (tail (erLaw x c) z) * tail (erLaw x c) z) volume a 1 :=
    intervalIntegrable_comp_tail (erLaw x c) (g := fun q => D n k q * q)
      (continuous_D.mul continuous_id) a 1
  have i2 := intervalIntegrable_dBench (n := n) (k := k) (a := a) (b := 1) (erLaw x c) t₀
  have e : dBench n k a 1 (erLaw x c) t₀ + ∫ z in a..1, D n k (tail (erLaw x c) z) * tail (erLaw x c) z =
      ∫ z in a..1, D n k (tail (erLaw x c) z) * (if z < t₀ then 1 else 0) := by
    unfold dBench
    rw [← intervalIntegral.integral_add i2 i1]
    refine intervalIntegral.integral_congr fun z _ => ?_
    ring
  have e2 : ∫ z in a..1, D n k (tail (erLaw x c) z) * (if z < t₀ then 1 else 0) =
      ∫ z in a..t₀, D n k (tail (erLaw x c) z) := by
    have ha1 := ht₀.1.trans ht₀.2
    rw [intervalIntegral.integral_of_le ha1, intervalIntegral.integral_of_le ht₀.1,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume t₀] with z hz
    by_cases h1 : z ∈ Set.Ioc a t₀
    · have h2 : z ∈ Set.Ioc a 1 := ⟨h1.1, h1.2.trans ht₀.2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, if_pos (lt_of_le_of_ne h1.2 hz), mul_one]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : z ∈ Set.Ioc a 1
      · rw [Set.indicator_of_mem h2, if_neg (fun h => h1 ⟨h2.1, h.le⟩), mul_zero]
      · rw [Set.indicator_of_notMem h2]
  rw [e2, integral_D_tail hkn hx hx1 hc ha] at e
  linarith

omit hk in
/-- The first variation below one. -/
theorem firstVar_lt (X : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Ico a 1) :
    firstVar n k lam a x c X t = lam * (∫ z in a..t, D n k (tail (erLaw x c) z)) +
      (1 - c) * x * Theta n k lam x - ((t - c) * X t - ∫ z in a..t, X z) := by
  unfold firstVar
  rw [dBench_erLaw hkn hx hx1 hc ha ⟨ht.1, ht.2.le⟩]
  simp only [Set.indicator, Set.mem_singleton_iff, ht.2.ne, if_false]
  unfold Theta; ring

omit hk in
/-- The candidate service function solves the integral equation. -/
theorem candidate_eq {t : ℝ} (ht : t ∈ Set.Ico (erU x c) 1) :
    (t - c) * (Theta n k lam x + lam * I n k (qs x c t))
      - ∫ z in (erU x c)..t, (Theta n k lam x + lam * I n k (qs x c z)) =
    lam * (∫ z in a..t, D n k (tail (erLaw x c) z)) + (1 - c) * x * Theta n k lam x := by
  have hF := isLaw_erLaw hx hx1.le hc ha
  haveI := hF.prob
  have hu := erU_le_one (c := c) hx1.le hc
  have i0 := fun p q => intervalIntegrable_comp_tail (erLaw x c) (continuous_D (n := n) (k := k)) p q
  have e1 : ∫ z in a..t, D n k (tail (erLaw x c) z) = ∫ z in (erU x c)..t, D n k (qs x c z) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i0 a (erU x c)) (i0 (erU x c) t)]
    have h1 : ∫ z in a..(erU x c), D n k (tail (erLaw x c) z) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0)]
      · simp
      · rw [uIoc_of_le ha]
        filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
        rw [tail_erLaw_low hx hx1.le hc ht.2 (lt_of_le_of_ne (ht.2.trans hu) ht1), D_one hkn]
    rw [h1, zero_add]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le ht.1] at hz
    beta_reduce
    rw [tail_erLaw_high hx hx1.le hc hz.1 (hz.2.trans_lt ht.2), qs]
  have hqc : ContinuousOn (qs x c) (Set.uIcc (erU x c) t) :=
    (continuousOn_qs hx hc).mono fun z hz => by rw [uIcc_of_le ht.1] at hz; exact hz.1
  have hq0 : ∀ z ∈ Set.uIcc (erU x c) t, 0 < qs x c z := fun z hz => by
    rw [uIcc_of_le ht.1] at hz; exact qs_pos hx hc hz.1
  have hIc : ContinuousOn (fun z => Theta n k lam x + lam * I n k (qs x c z)) (Set.uIcc (erU x c) t) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_I.comp hqc hq0))
  have hDc : ContinuousOn (fun z => lam * D n k (qs x c z)) (Set.uIcc (erU x c) t) :=
    continuousOn_const.mul (continuous_D.comp_continuousOn hqc)
  have e2 : ∫ z in (erU x c)..t, ((Theta n k lam x + lam * I n k (qs x c z)) + lam * D n k (qs x c z)) =
      (t - c) * (Theta n k lam x + lam * I n k (qs x c t)) -
        (erU x c - c) * (Theta n k lam x + lam * I n k (qs x c (erU x c))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => (z - c) * (Theta n k lam x + lam * I n k (qs x c z))) (fun z hz => ?_)
      (hIc.add hDc).intervalIntegrable
    have h0 := hq0 z hz
    rw [uIcc_of_le ht.1] at hz
    have hzc : z - c ≠ 0 := (sub_pos.2 ((c_lt_erU hx hc).trans_le hz.1)).ne'
    refine (((hasDerivAt_id z).sub_const c).mul ((((hasDerivAt_I h0).comp z
      (hasDerivAt_qs hx hc hz.1)).const_mul lam).const_add (Theta n k lam x))).congr_deriv ?_
    simp only [id, Function.comp]
    field_simp
  rw [intervalIntegral.integral_add hIc.intervalIntegrable hDc.intervalIntegrable,
    intervalIntegral.integral_const_mul, qs_u hx hc, I_one] at e2
  rw [e1]
  have h2 : erU x c - c = (1 - c) * x := by unfold erU; ring
  rw [h2] at e2
  linarith

end eval

/-! ### Uniqueness for the integral equation -/

/-- A bounded measurable `δ` with `(t-c)δ(t)=∫_u^t δ` a.e. on `(u,1)` has zero primitive. -/
theorem primitive_zero {u : ℝ} (hcu : c < u) (hu1 : u < 1) {δ : ℝ → ℝ}
    (hi : IntervalIntegrable δ volume u 1)
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo u 1)), (t - c) * δ t = ∫ z in u..t, δ z) :
    ∀ t ∈ Set.Icc u 1, ∫ z in u..t, δ z = 0 := by
  set Δ : ℝ → ℝ := fun t => ∫ z in u..t, δ z with hΔ
  have hcont : ContinuousOn Δ (Set.Icc u 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rwa [uIcc_of_le hu1.le] at this
  have hpos : ∀ t ∈ Set.Icc u 1, t - c ≠ 0 := fun t ht => (sub_pos.2 (hcu.trans_le ht.1)).ne'
  set g : ℝ → ℝ := fun t => Δ t / (t - c) with hg
  have hgc : ContinuousOn g (Set.Icc u 1) := hcont.div (by fun_prop) hpos
  have hsub : ∀ t ∈ Set.Icc u 1, Δ t = ∫ z in u..t, g z := by
    intro t ht
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    rw [ae_restrict_iff' measurableSet_Ioo] at h
    filter_upwards [h, Measure.ae_ne volume (1 : ℝ)] with z h1 hne hz
    have hz1 : z ∈ Set.Ioo u 1 := ⟨hz.1, lt_of_le_of_ne (hz.2.trans ht.2) hne⟩
    have h2 := h1 hz1
    rw [hg]; simp only
    rw [eq_div_iff (hpos z ⟨hz1.1.le, hz1.2.le⟩), mul_comm]; exact h2
  have hderiv : ∀ t ∈ Set.Ioo u 1, HasDerivAt Δ (g t) t := by
    intro t ht
    have hgi : IntervalIntegrable g volume u t :=
      (hgc.mono (by rw [uIcc_of_le ht.1.le]; exact Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    have hat : ContinuousAt g t := hgc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have h1 := intervalIntegral.integral_hasDerivAt_right hgi
      ((hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hat
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz using hsub z hz
  intro t ht
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := g) (f' := fun _ => 0) ht.1
    (hgc.mono (Set.Icc_subset_Icc_right ht.2)) (fun y hy => ?_) intervalIntegrable_const
  · have h0 : g u = 0 := by simp [hg, hΔ]
    rw [h0, intervalIntegral.integral_zero, sub_zero, hg] at h1
    exact (div_eq_zero_iff.1 h1.symm).resolve_right (hpos t ht)
  · have hy' : y ∈ Set.Ioo u 1 := ⟨hy.1, hy.2.trans_le ht.2⟩
    have h0 := hpos y ⟨hy'.1.le, hy'.2.le⟩
    refine ((hderiv y hy').div ((hasDerivAt_id y).sub_const c) h0).congr_deriv ?_
    simp only [hg, id]; field_simp; ring

/-! ### Theorem 2 -/

/-- The service formula for any mechanism whose loss never exceeds `Ψ(x,c)`. -/
theorem service_of_optimal (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (hx : 0 < x)
    (hx1 : x < 1) (hc0 : 0 ≤ c) (hc : c < 1) (ha : a ≤ erU x c) (M : Mechanism n k a 1)
    (hopt : ∀ F ∈ Laws a 1, loss lam M F ≤ ((psi n k lam x c : ℝ) : EReal)) :
    (∀ t ∈ Set.Ico a (erU x c), M.service (erLaw x c) t = 0) ∧
    (∀ t ∈ Set.Ico (erU x c) 1, M.service (erLaw x c) t = Theta n k lam x + lam * I n k (qs x c t)) ∧
    M.service (erLaw x c) 1 = A n k x / (n * x) ∧
    k - M.sales (erLaw x c) = n * Delta n k lam x := by
  have hF := isLaw_erLaw hx hx1.le hc ha
  haveI := hF.prob
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu1 : erU x c < 1 := by unfold erU; nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 hx1)]
  have hcu := c_lt_erU hx hc
  have ha1 : a < 1 := ha.trans_lt hu1
  have huI : erU x c ∈ Set.Icc a 1 := ⟨ha, hu1.le⟩
  set X := M.service (erLaw x c) with hX
  have hXm : Measurable X := M.measurable_service _
  have hX0 : ∀ t ∈ Set.Icc a 1, 0 ≤ X t := fun t ht => M.service_nonneg hF ht
  have hXmono : MonotoneOn X (Set.Icc a 1) := M.service_mono hF
  have hXb : ∀ t ∈ Set.Icc a 1, |X t| ≤ 1 := fun t ht => M.abs_service_le hF ht
  have hXii : ∀ p ∈ Set.Icc a 1, ∀ q ∈ Set.Icc a 1, IntervalIntegrable X volume p q :=
    fun p hp q hq => (hXmono.mono (ordConnected_Icc.uIcc_subset hp hq)).intervalIntegrable
  -- Step 1: the first variation is nonpositive in every direction
  obtain ⟨K, hK0, hK⟩ := first_variation hk hkn hlam ha0 hx hx1.le hc0 hc ha
  have hvar : ∀ t ∈ Set.Icc a 1, firstVar n k lam a x c X t ≤ 0 := by
    intro t ht
    by_contra hcon
    push Not at hcon
    set φ := (n : ℝ) * firstVar n k lam a x c X t
    have hφ : 0 < φ := mul_pos hn' hcon
    set ε := min 1 (φ / (2 * (K + 1)))
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have h1 := (hK M t ht ε ⟨hε0.le, hε1⟩).trans (hopt _ (isLaw_mix hF ht hε0.le hε1))
    rw [EReal.coe_le_coe_iff] at h1
    have h2 : ε * (2 * (K + 1)) ≤ φ := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith [mul_pos hε0 hφ, mul_pos hε0 hε0]
  -- Step 2: its average under `F⋆` is `∫_d^u X ≥ 0`
  have hlow0 : 0 ≤ ∫ z in a..(erU x c), X z :=
    intervalIntegral.integral_nonneg ha fun t ht => hX0 t ⟨ht.1, ht.2.trans hu1.le⟩
  have mind : Measurable (({1} : Set ℝ).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (measurableSet_singleton 1)
  have hDm : Measurable fun z => D n k (tail (erLaw x c) z) :=
    continuous_D.measurable.comp (measurable_tail _)
  obtain ⟨BD, hBD0, hBD⟩ := bdd_comp_tail (erLaw x c) (continuous_D (n := n) (k := k))
  have hprim : ∀ {ξ : ℝ → ℝ} {B : ℝ}, Measurable ξ → (∀ z ∈ Set.Icc a 1, |ξ z| ≤ B) →
      Integrable (fun t => ∫ z in a..t, ξ z) (erLaw x c) := by
    intro ξ B hm hB
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, ha1.le⟩)
    have h1 : Measurable fun t => ∫ y in Set.Ioc a t, ξ y := by
      have h2 : (fun t => ∫ y in Set.Ioc a t, ξ y) =
          fun t => ∫ y, (Set.Ioc a t).indicator ξ y := by
        ext t; rw [integral_indicator measurableSet_Ioc]
      rw [h2]
      have h3 : StronglyMeasurable (Function.uncurry fun (t y : ℝ) => (Set.Ioc a t).indicator ξ y) := by
        have h4 : (Function.uncurry fun (t y : ℝ) => (Set.Ioc a t).indicator ξ y) =
            {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ p.1}.indicator fun p => ξ p.2 := by
          ext p; simp [Function.uncurry, Set.indicator]
        rw [h4]
        exact ((hm.comp measurable_snd).indicator ((measurableSet_lt measurable_const
          measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))).stronglyMeasurable
      exact h3.integral_prod_right.measurable
    refine Integrable.of_bound (C := B * (1 - a)) ?_ ?_
    · exact h1.aestronglyMeasurable.congr (hF.ae_mem.mono fun t ht => by
        beta_reduce; rw [intervalIntegral.integral_of_le ht.1])
    · filter_upwards [hF.ae_mem] with t ht
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun z hz => ?_).trans ?_
      · rw [uIoc_of_le ht.1] at hz; exact hB z ⟨hz.1.le, hz.2.trans ht.2⟩
      · rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
        exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB0
  have iD := hprim hDm (fun z _ => hBD z)
  have iX := hprim hXm hXb
  have iXF : Integrable X (erLaw x c) := Integrable.of_bound hXm.aestronglyMeasurable 1
    (hF.ae_mem.mono hXb)
  have iind : Integrable (({1} : Set ℝ).indicator (fun _ => (1 : ℝ))) (erLaw x c) :=
    (integrable_const _).indicator (measurableSet_singleton 1)
  have iindX : Integrable (fun t => ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * X t) (erLaw x c) := by
    refine iXF.mono (mind.mul hXm).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    by_cases h : t = 1 <;> simp [Set.indicator, h]
  have itX : Integrable (fun t => t * X t) (erLaw x c) := by
    refine Integrable.of_bound (measurable_id.mul hXm).aestronglyMeasurable 1 ?_
    filter_upwards [hF.ae_mem] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha0.trans ht.1)]
    exact mul_le_one₀ ht.2 (abs_nonneg _) (hXb t ht)
  have eA : ∫ t, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t ∂(erLaw x c) = x := by
    rw [integral_indicator_const _ (measurableSet_singleton 1), erLaw_atom hx hx1.le hc]; simp
  have eAX : ∫ t, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * X t ∂(erLaw x c) = x * X 1 := by
    have : ∀ t, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * X t =
        ({1} : Set ℝ).indicator (fun _ => X 1) t := by
      intro t; by_cases h : t = 1
      · subst h; simp
      · simp [Set.indicator, h]
    simp_rw [this]
    rw [integral_indicator_const _ (measurableSet_singleton 1), erLaw_atom hx hx1.le hc, smul_eq_mul]
  set R : ℝ → ℝ := fun t => lam * ((∫ z in a..t, D n k (tail (erLaw x c) z)) - (1 - c) * x * I n k x)
    - (1 - c) * D n k x * (({1} : Set ℝ).indicator (fun _ => 1) t - x)
    - ((t * X t - ∫ z in a..t, X z) - c * X t
        - (1 - c) * (({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * X t)) with hR
  have hRe : ∀ t ∈ Set.Icc a 1, firstVar n k lam a x c X t = R t := by
    intro t ht
    unfold firstVar
    rw [dBench_erLaw hkn hx hx1 hc ha ht]; simp only [hR]; ring
  have j1 : Integrable (fun t => lam * ((∫ z in a..t, D n k (tail (erLaw x c) z)) -
      (1 - c) * x * I n k x)) (erLaw x c) := (iD.sub (integrable_const _)).const_mul lam
  have j2 : Integrable (fun t => (1 - c) * D n k x * (({1} : Set ℝ).indicator (fun _ => 1) t - x))
      (erLaw x c) := (iind.sub (integrable_const _)).const_mul _
  have j3 : Integrable (fun t => (t * X t - ∫ z in a..t, X z) - c * X t
        - (1 - c) * (({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * X t)) (erLaw x c) :=
    ((itX.sub iX).sub (iXF.const_mul c)).sub (iindX.const_mul _)
  have hRi : Integrable R (erLaw x c) := (j1.sub j2).sub j3
  have hRint : ∫ t, R t ∂(erLaw x c) = ∫ z in a..(erU x c), X z := by
    have k1 : ∫ t, lam * ((∫ z in a..t, D n k (tail (erLaw x c) z)) - (1 - c) * x * I n k x)
        ∂(erLaw x c) = 0 := by
      rw [integral_const_mul, integral_sub iD (integrable_const _),
        integral_primitive hF hDm (fun z _ => hBD z) ha1.le, integral_D_tail hkn hx hx1 hc ha]
      simp
    have k2 : ∫ t, (1 - c) * D n k x * (({1} : Set ℝ).indicator (fun _ => 1) t - x) ∂(erLaw x c) = 0 := by
      rw [integral_const_mul, integral_sub iind (integrable_const _), eA]; simp
    have k3 : ∫ t, ((t * X t - ∫ z in a..t, X z) - c * X t
        - (1 - c) * (({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * X t)) ∂(erLaw x c) =
        -∫ z in a..(erU x c), X z := by
      rw [integral_sub_sub (f := fun t => t * X t - ∫ z in a..t, X z) (itX.sub iX) (iXF.const_mul c)
        (iindX.const_mul _), integral_const_mul,
        integral_const_mul, eAX, identity_erLaw hx hx1.le hc ha hXm hXb]; ring
    simp only [hR]
    rw [integral_sub_sub j1 j2 j3, k1, k2, k3]; ring
  have hR0 : ∀ᵐ t ∂(erLaw x c), R t ≤ 0 := hF.ae_mem.mono fun t ht => hRe t ht ▸ hvar t ht
  have hRz : ∫ t, R t ∂(erLaw x c) = 0 :=
    le_antisymm (integral_nonpos_of_ae hR0) (hRint ▸ hlow0)
  have hlowz : ∫ z in a..(erU x c), X z = 0 := hRint ▸ hRz
  have hRae : ∀ᵐ t ∂(erLaw x c), R t = 0 := by
    have h1 := (integral_eq_zero_iff_of_nonneg_ae (f := fun t => -R t)
      (hR0.mono fun t ht => by simpa using ht) hRi.neg).1 (by rw [integral_neg, hRz, neg_zero])
    exact h1.mono fun t ht => by simpa using ht
  -- Step 3: solve the integral equation on `(u,1)`
  set X₀ : ℝ → ℝ := fun t => Theta n k lam x + lam * I n k (qs x c t) with hX₀
  have hX₀c : ContinuousOn X₀ (Set.Icc (erU x c) 1) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_I.comp
      ((continuousOn_qs hx hc).mono fun t ht => ht.1) fun t ht => qs_pos hx hc ht.1))
  have hX₀i : IntervalIntegrable X₀ volume (erU x c) 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rwa [uIcc_of_le hu1.le]
  have hXi := hXii _ huI 1 ⟨ha1.le, le_rfl⟩
  have hsplit : ∀ t ∈ Set.Icc (erU x c) 1, ∫ z in a..t, X z = ∫ z in (erU x c)..t, X z := by
    intro t ht
    rw [← intervalIntegral.integral_add_adjacent_intervals (hXii a ⟨le_rfl, ha1.le⟩ _ huI)
      (hXii _ huI t ⟨ha.trans ht.1, ht.2⟩), hlowz, zero_add]
  have hsubi : ∀ t ∈ Set.Icc (erU x c) 1, IntervalIntegrable X₀ volume (erU x c) t := fun t ht =>
    hX₀i.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hu1.le]; exact Set.Icc_subset_Icc_right ht.2)
  have heq := (ae_erLaw_imp hx hc hRae).2
  have hode : ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)),
      (t - c) * (X t - X₀ t) = ∫ z in (erU x c)..t, (X z - X₀ z) := by
    filter_upwards [heq, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    have ht' : t ∈ Set.Icc (erU x c) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [← hRe t ⟨ha.trans ht.1.le, ht.2.le⟩, firstVar_lt hkn hx hx1 hc ha X
      (⟨ha.trans ht.1.le, ht.2⟩ : t ∈ Set.Ico a 1), hsplit t ht'] at h1
    have h2 := candidate_eq (n := n) (k := k) (lam := lam) hkn hx hx1 hc ha (t := t) ⟨ht.1.le, ht.2⟩
    rw [intervalIntegral.integral_sub (hXii _ huI t ⟨ha.trans ht.1.le, ht.2.le⟩) (hsubi t ht')]
    change _ - ∫ z in (erU x c)..t, X₀ z = _ at h2
    simp only [hX₀] at h2 ⊢
    linarith
  have hprim0 := primitive_zero hcu hu1 (hXi.sub hX₀i) hode
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)), X t = X₀ t := by
    filter_upwards [hode, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    rw [hprim0 t ⟨ht.1.le, ht.2.le⟩] at h1
    have : t - c ≠ 0 := (sub_pos.2 (hcu.trans ht.1)).ne'
    linarith [(mul_eq_zero.1 h1).resolve_left this]
  have hdense : ∀ p q, erU x c ≤ p → p < q → q ≤ 1 → ∃ t ∈ Set.Ioo p q, X t = X₀ t := by
    intro p q hp hpq hq
    by_contra hcon
    push Not at hcon
    have h1 : volume.restrict (Set.Ioo (erU x c) 1) {t | ¬ X t = X₀ t} = 0 := hae
    rw [Measure.restrict_apply' measurableSet_Ioo] at h1
    have h3 : Set.Ioo p q ⊆ {t | ¬ X t = X₀ t} ∩ Set.Ioo (erU x c) 1 := fun t ht =>
      ⟨hcon t ht, hp.trans_lt ht.1, ht.2.trans_le hq⟩
    have h2 : volume (Set.Ioo p q) = 0 := measure_mono_null h3 h1
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2; linarith
  have hle : ∀ t ∈ Set.Ico (erU x c) 1, X t ≤ X₀ t := by
    intro t ht
    have h1 : Tendsto X₀ (𝓝[>] t) (𝓝 (X₀ t)) := by
      have h3 := (hX₀c t ⟨ht.1, ht.2.le⟩).tendsto
      refine h3.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT ht.2]
      exact nhdsWithin_mono _ fun z hz => ⟨ht.1.trans hz.1.le, hz.2.le⟩
    by_contra hlt
    push Not at hlt
    have h9 := h1.eventually_lt_const hlt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h9
    obtain ⟨e, he, h10⟩ := h9
    obtain ⟨y, hy, hyX⟩ := hdense t (min (t + e) 1) ht.1 (lt_min (by linarith) ht.2) (min_le_right _ _)
    have h11 := h10 (y := y) (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy.1)]
      linarith [hy.2, min_le_left (t + e) 1]) hy.1
    have h12 := hXmono ⟨ha.trans ht.1, ht.2.le⟩
      ⟨ha.trans (ht.1.trans hy.1.le), (hy.2.trans_le (min_le_right _ _)).le⟩ hy.1.le
    linarith
  have hge : ∀ t ∈ Set.Ioo (erU x c) 1, X₀ t ≤ X t := by
    intro t ht
    have h1 : Tendsto X₀ (𝓝[<] t) (𝓝 (X₀ t)) := by
      have h3 := (hX₀c t ⟨ht.1.le, ht.2.le⟩).tendsto
      refine h3.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT ht.1]
      exact nhdsWithin_mono _ fun z hz => ⟨hz.1.le, (hz.2.trans ht.2).le⟩
    by_contra hlt
    push Not at hlt
    have h9 := h1.eventually_const_lt hlt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h9
    obtain ⟨e, he, h10⟩ := h9
    obtain ⟨y, hy, hyX⟩ := hdense (max (t - e) (erU x c)) t (le_max_right _ _)
      (max_lt (by linarith) ht.1) ht.2.le
    have h11 := h10 (y := y) (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy.2)]
      linarith [hy.1, le_max_left (t - e) (erU x c)]) hy.2
    have h12 := hXmono ⟨ha.trans ((le_max_right _ _).trans hy.1.le), (hy.2.trans ht.2).le⟩
      ⟨ha.trans ht.1.le, ht.2.le⟩ hy.2.le
    linarith
  -- the value at `u`
  have hXu : X₀ (erU x c) ≤ X (erU x c) := by
    have h1 := hvar _ huI
    rw [firstVar_lt hkn hx hx1 hc ha X ⟨ha, hu1⟩, hlowz] at h1
    have h2 : (∫ z in a..(erU x c), D n k (tail (erLaw x c) z)) = 0 := by
      have h3 := candidate_eq (n := n) (k := k) (lam := lam) hkn hx hx1 hc ha (t := erU x c) ⟨le_rfl, hu1⟩
      rw [intervalIntegral.integral_same, qs_u hx hc, I_one] at h3
      have h4 : erU x c - c = (1 - c) * x := by unfold erU; ring
      rw [h4] at h3
      have : lam * (∫ z in a..(erU x c), D n k (tail (erLaw x c) z)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hlam.ne'
    have h4 : erU x c - c = (1 - c) * x := by unfold erU; ring
    rw [h2, h4] at h1
    have h5 : 0 < (1 - c) * x := mul_pos (sub_pos.2 hc) hx
    simp only [hX₀]
    rw [qs_u hx hc, I_one]
    nlinarith
  have hmid : ∀ t ∈ Set.Ico (erU x c) 1, X t = X₀ t := by
    intro t ht
    refine le_antisymm (hle t ht) ?_
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact hXu
    · exact hge t ⟨h, ht.2⟩
  -- the value at one
  have hone : X 1 = A n k x / (n * x) := by
    have h1 := (M.le_loss ha1.le ha0 lam hF).trans (hopt _ hF)
    rw [EReal.coe_le_coe_iff, Bench_erLaw hx hx1.le hc hkn.le ha,
      M.revR_erLaw ha0 hx hx1.le hc ha ha1.le] at h1
    have h2 := M.salesOne_le hF
    rw [erLaw_atom hx hx1.le hc] at h2
    have h3 : 0 ≤ ∑ i, ∫ v, (∫ t in a..(erU x c), M.xi v i t) ∂(iid n (erLaw x c)) :=
      Finset.sum_nonneg fun i _ => M.integral_low_nonneg hx hx1.le hc ha i
    have h4 := mul_le_mul_of_nonneg_left (M.sales_le hF) hc0
    have h5 : A n k x ≤ M.salesOne (erLaw x c) := by
      unfold psi at h1
      have h6 : 0 < 1 - c := sub_pos.2 hc
      by_contra h7; push Not at h7
      nlinarith [mul_lt_mul_of_pos_left h7 h6]
    have h6 := M.salesOne_eq_service hF hn
    rw [erLaw_atom hx hx1.le hc] at h6
    rw [eq_div_iff (by positivity)]
    change _ = n * (x * X 1) at h6
    linarith
  refine ⟨fun t ht => ?_, hmid, hone, ?_⟩
  · have ht1 : t ∈ Set.Icc a 1 := ⟨ht.1, ht.2.le.trans hu1.le⟩
    refine le_antisymm ?_ (hX0 t ht1)
    have h1 : (erU x c - t) * X t ≤ ∫ z in t..(erU x c), X z := by
      have := intervalIntegral.integral_mono_on ht.2.le (intervalIntegrable_const (c := X t))
        (hXii t ht1 _ huI) fun z hz => hXmono ht1 ⟨ht.1.trans hz.1, hz.2.trans hu1.le⟩ hz.1
      simpa using this
    have h2 : 0 ≤ ∫ z in a..t, X z := intervalIntegral.integral_nonneg ht.1 fun z hz =>
      hX0 z ⟨hz.1, hz.2.trans ht1.2⟩
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hXii a ⟨le_rfl, ha1.le⟩ t ht1)
      (hXii t ht1 _ huI)
    rw [hlowz] at h3
    have h4 : 0 < erU x c - t := sub_pos.2 ht.2
    nlinarith
  · -- expected sales
    have hXbd : ∀ t ∈ Set.Icc (erU x c) 1, |X t| ≤ 1 := fun t ht => hXb t ⟨ha.trans ht.1, ht.2⟩
    have e1 : ∫ t in (erU x c)..1, (1 - c) * x / (t - c) ^ 2 * X t =
        ∫ t in (erU x c)..1, (1 - c) * x / (t - c) ^ 2 * X₀ t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hu1.le]
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
      rw [hmid t ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩]
    have e2 : ∫ t in (erU x c)..1, (1 - c) * x / (t - c) ^ 2 * X₀ t =
        -(Theta n k lam x * qs x c 1 + lam * (qs x c 1 * I n k (qs x c 1) - L n k (qs x c 1))) -
        -(Theta n k lam x * qs x c (erU x c) + lam * (qs x c (erU x c) * I n k (qs x c (erU x c))
          - L n k (qs x c (erU x c)))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -(Theta n k lam x * qs x c t + lam * (qs x c t * I n k (qs x c t)
          - L n k (qs x c t)))) (fun t ht => ?_) ?_
      · rw [uIcc_of_le hu1.le] at ht
        have h0 := qs_pos hx hc ht.1
        have htc : t - c ≠ 0 := (sub_pos.2 (hcu.trans_le ht.1)).ne'
        have hq := hasDerivAt_qs hx hc ht.1
        refine ((hq.const_mul (Theta n k lam x)).add (((hq.mul ((hasDerivAt_I h0).comp t hq)).sub
          ((hasDerivAt_L (qs x c t)).comp t hq)).const_mul lam)).neg.congr_deriv ?_
        have h3 : (1 - c) * x = qs x c t * (t - c) := by unfold qs; field_simp
        simp only [Function.comp, hX₀]
        rw [h3]; field_simp; ring
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu1.le]
        exact ((dens_continuousOn hx hc).mono fun t ht => ht.1).mul hX₀c
    rw [M.sales_eq_service hF hn]
    change _ - n * ∫ t, X t ∂(erLaw x c) = _
    rw [integral_erLaw_of_bdd hx hc hXm hXbd hu1.le, e1, e2, hone, qs_one hc, qs_u hx hc, I_one, L_one]
    have h1 := n_mul_L (k := k) hkn.le hn x
    have h2 : (n : ℝ) * (x * (A n k x / (n * x))) = A n k x := by field_simp
    rw [mul_add, h2]
    unfold Delta Theta J
    linear_combination -h1

/-- **Theorem 2 (service and unsold units) with Lemma 5.** For every unrestricted optimal mechanism the average
service probability `X` is given by (B-6); in particular `X(a)=Θ(x)`, and the expected number of
unsold units under `F⋆` is `nΔ(x)`. -/
theorem theorem2 (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {M : Mechanism n k a 1} (hM : IsOptimal lam univ M) :
    let X := M.service (Fstar n k lam a)
    let x := xOpt n k lam a
    let u := uOpt n k lam a
    let c := cOpt n k lam a
    (∀ t ∈ Set.Ico a u, X t = 0) ∧
    (∀ t ∈ Set.Ico u 1, X t = Theta n k lam x + lam * I n k ((u - c) / (t - c))) ∧
    X 1 = A n k x / (n * x) ∧
    X a = Theta n k lam x ∧
    k - M.sales (Fstar n k lam a) = n * Delta n k lam x := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hu := erU_table (a := a) hk hkn hlam
  obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam ha1
  have hw := ((theorem1 hk hkn hlam ha0 ha1 hS).2.2.2.2.2.2.2 M hM).2
  have hopt : ∀ F ∈ Laws a 1, loss lam M F ≤
      ((psi n k lam (xOpt n k lam a) (cOpt n k lam a) : ℝ) : EReal) := fun F hF =>
    (le_iSup₂ (f := fun F' _ => loss lam M F') F hF).trans hw.le
  obtain ⟨h1, h2, h3, h4⟩ := service_of_optimal hk hkn hlam ha0 H.hx H.hx1
    (cOpt_nonneg hk hkn hlam) H.hc H.ha M hopt
  rw [hu] at h1 h2
  have h2' : ∀ t ∈ Set.Ico (uOpt n k lam a) 1, M.service (Fstar n k lam a) t =
      Theta n k lam (xOpt n k lam a) + lam * I n k ((uOpt n k lam a - cOpt n k lam a) /
        (t - cOpt n k lam a)) := by
    intro t ht
    have e : uOpt n k lam a - cOpt n k lam a = (1 - cOpt n k lam a) * xOpt n k lam a := by
      rw [← hu]; unfold erU; ring
    rw [e]; exact h2 t ht
  refine ⟨h1, h2', h3, ?_, h4⟩
  have hu1 : uOpt n k lam a < 1 := hu ▸ H.u_lt_one
  rcases eq_or_lt_of_le (le_uOpt (n := n) (k := k) (lam := lam) (a := a)) with h | h
  · rw [h2' a ⟨h.symm.le, ha1⟩, ← h, div_self, I_one, mul_zero, add_zero]
    have := H.tc_pos le_rfl
    rw [hu, ← h] at this
    exact this.ne'
  · refine (h1 a ⟨le_rfl, h⟩).trans ?_
    have h5 : a ≤ aLow n k lam := by
      by_contra h6
      unfold uOpt at h; rw [if_neg h6] at h; exact lt_irrefl _ h
    exact ((slacks (a := a) hk hkn hlam ha1).2.2.1.2 h5).symm

/-! ### The floor atom and the strict gap -/

/-- A standard mechanism never serves a bid at the floor when all rivals are strictly above. -/
theorem standard_floor_zero (hk : 1 ≤ k) (hkn : k < n) (ha1 : a ≤ 1) {M : Mechanism n k a 1}
    (hM : M ∈ standard n k a 1) {F : Measure ℝ} (hF : IsLaw a 1 F) (hF0 : F {a} = 0) :
    M.service F a = 0 := by
  haveI := hF.prob
  have haI : a ∈ Set.Icc a 1 := ⟨le_rfl, ha1⟩
  have hae : ∀ᵐ v ∂(iid n F), ∀ j, v j ≠ a := by
    rw [ae_all_iff]
    intro j
    have h1 : ∀ᵐ t ∂F, t ≠ a := by rw [ae_iff]; simpa using hF0
    exact (measurePreserving_eval (fun _ : Fin n => F) j).quasiMeasurePreserving.ae h1
  unfold Mechanism.service
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hF.ae_box (n := n), hae] with v hv hne
  refine hM _ (box_update hv i haI) i ?_
  rw [Function.update_self, lt_ordStat_iff _ hk hkn.le]
  classical
  have h2 : (Finset.univ.erase i : Finset (Fin n)) ⊆
      (Finset.univ.filter fun j => Function.update v i a j ∈ Ioi a) := by
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_of_ne hji, Set.mem_Ioi]
    exact lt_of_le_of_ne (hv j).1 (hne j).symm
  have h3 := Finset.card_le_card h2
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h3
  have h4 : cnt (Ioi a) (Function.update v i a) =
      #(Finset.univ.filter fun j => Function.update v i a j ∈ Ioi a) := by unfold cnt; congr
  rw [h4]; omega

/-- **Equation (B-8).** For `a>a̲`, replacing each draw from `F⋆` by the floor with probability `ε`
raises the loss of *every* mechanism at rate `n(a-c)(Θ(x)-X(a))`, with a uniform quadratic error. -/
theorem eq_atom (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr : aLow n k lam < a) :
    ∃ K, 0 ≤ K ∧ ∀ M : Mechanism n k a 1, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      ((Vopt n k lam a + n * ε * (a - cOpt n k lam a) *
        (Theta n k lam (xOpt n k lam a) - M.service (Fstar n k lam a) a) - K * ε ^ 2 : ℝ) : EReal) ≤
        loss lam M (mix ε (Fstar n k lam a) a) := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hu : erU (xOpt n k lam a) (cOpt n k lam a) = a := by
    rw [erU_table hk hkn hlam]; unfold uOpt; rw [if_neg (not_le.2 hr)]
  obtain ⟨K, hK0, hK⟩ := first_variation hk hkn hlam ha0 H.hx H.hx1.le (cOpt_nonneg hk hkn hlam)
    H.hc H.ha
  refine ⟨K, hK0, fun M ε hε => ?_⟩
  refine le_trans (le_of_eq ?_) (hK M a ⟨le_rfl, ha1.le⟩ ε hε)
  rw [firstVar_lt hkn H.hx H.hx1 H.hc H.ha _ ⟨le_rfl, ha1⟩]
  simp only [intervalIntegral.integral_same]
  have e : (1 - cOpt n k lam a) * xOpt n k lam a = a - cOpt n k lam a := by
    unfold erU at hu; linarith
  rw [e, EReal.coe_eq_coe_iff]
  change Vopt n k lam a + _ - _ = Vopt n k lam a + _ - _
  rw [Fstar]; ring

/-- **Theorem 2, last claim.** If `a>a̲`, one perturbed law beats every standard mechanism uniformly,
so the standard value is strictly larger. -/
theorem theorem2_standard_uniform (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr : aLow n k lam < a) :
    ∃ F ∈ Laws a 1, ∃ δ > 0, ∀ M ∈ standard n k a 1,
      ((Vopt n k lam a + δ : ℝ) : EReal) ≤ loss lam M F := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hu : erU (xOpt n k lam a) (cOpt n k lam a) = a := by
    rw [erU_table hk hkn hlam]; unfold uOpt; rw [if_neg (not_le.2 hr)]
  obtain ⟨K, hK0, hK⟩ := eq_atom hk hkn hlam ha0 ha1 hr
  have hΘ : 0 < Theta n k lam (xOpt n k lam a) := by
    obtain ⟨s1, -, s3, -⟩ := slacks (a := a) hk hkn hlam ha1
    exact lt_of_le_of_ne s1 fun h => not_le.2 hr (s3.1 h.symm)
  have hac : 0 < a - cOpt n k lam a := by have := H.tc_pos le_rfl; rwa [hu] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set φ := (n : ℝ) * (a - cOpt n k lam a) * Theta n k lam (xOpt n k lam a)
  have hφ : 0 < φ := by positivity
  set ε := min 1 (φ / (2 * (K + 1)))
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε * (2 * (K + 1)) ≤ φ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  refine ⟨_, isLaw_mix H.isLaw ⟨le_rfl, ha1.le⟩ hε0.le hε1, ε * φ / 2, by positivity, fun M hM => ?_⟩
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hK M ε ⟨hε0.le, hε1⟩)
  have h0 : M.service (Fstar n k lam a) a = 0 := by
    refine standard_floor_zero hk hkn ha1.le hM H.isLaw ?_
    haveI := H.isLaw.prob
    have := erLaw_singleton H.hx H.hx1.le H.hc ha1.ne
    rwa [measureReal_eq_zero_iff] at this
  rw [h0, sub_zero]
  have e : (n : ℝ) * ε * (a - cOpt n k lam a) * Theta n k lam (xOpt n k lam a) = ε * φ := by ring
  rw [e]
  nlinarith [mul_pos hε0 hε0]

theorem theorem2_standard (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr : aLow n k lam < a) :
    value lam (univ : Set (Mechanism n k a 1)) < value lam (standard n k a 1) := by
  obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam ha1
  rw [(theorem1 hk hkn hlam ha0 ha1 hS).2.2.2.2.2.1]
  obtain ⟨F, hF, δ, hδ, h⟩ := theorem2_standard_uniform hk hkn hlam ha0 ha1 hr
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith : _ < Vopt n k lam a + δ))
    (le_iInf₂ fun M hM => (h M hM).trans (le_iSup₂ (f := fun F' _ => loss lam M F') F hF))

end RMUA
