import RobustMultiUnitAuctions.Theorem1

/-!
# One-sided perturbations of nature's law (Appendix B.3)

`mix ε F t₀ = (1-ε)F + ε δ_{t₀}`. The main result `first_variation` is a lower bound on the loss of
*every* mechanism at such a perturbation of `F⋆`, with a quadratic remainder that is uniform over
mechanisms. The floor atom `t₀=a` gives (B-8).
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b x c lam : ℝ}

theorem integral_sub_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ z, (f z - g z - h z) ∂μ = ∫ z, f z ∂μ - ∫ z, g z ∂μ - ∫ z, h z ∂μ := by
  have h1 : ∫ z, (f z - g z - h z) ∂μ = ∫ z, (f z - g z) ∂μ - ∫ z, h z ∂μ :=
    integral_sub (hf.sub hg) hh
  rw [h1, integral_sub hf hg]

/-- `(1-ε)F+εδ_{t₀}`. -/
noncomputable def mix (ε : ℝ) (F : Measure ℝ) (t₀ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac t₀

section mix
variable {F : Measure ℝ} {ε t₀ : ℝ} (hF : IsLaw a b F) (ht₀ : t₀ ∈ Set.Icc a b) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
include hF h0 h1

theorem mix_real {S : Set ℝ} (hS : MeasurableSet S) :
    (mix ε F t₀).real S = (1 - ε) * F.real S + ε * S.indicator (fun _ => 1) t₀ := by
  haveI := hF.prob
  haveI : IsFiniteMeasure (ENNReal.ofReal (1 - ε) • F) := Measure.smul_finite _ (by simp)
  haveI : IsFiniteMeasure (ENNReal.ofReal ε • Measure.dirac t₀ : Measure ℝ) :=
    Measure.smul_finite _ (by simp)
  unfold mix
  rw [measureReal_add_apply, measureReal_def, measureReal_def, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hS, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0, ← measureReal_def]
  by_cases h : t₀ ∈ S <;> simp [h]

include ht₀ in
theorem isLaw_mix : IsLaw a b (mix ε F t₀) := by
  haveI := hF.prob
  refine ⟨⟨?_⟩, ?_⟩
  · unfold mix
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) h0]
    simp
  · unfold mix
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hF.supp,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [ht₀.1, ht₀.2]

theorem tail_mix (z : ℝ) :
    tail (mix ε F t₀) z = tail F z + ε * ((if z < t₀ then 1 else 0) - tail F z) := by
  unfold tail
  rw [mix_real hF h0 h1 measurableSet_Ioi]
  by_cases h : z < t₀ <;> simp [h] <;> ring

omit hF in
theorem integral_mix {φ : ℝ → ℝ} (hm : Measurable φ) (hi : Integrable φ F) :
    ∫ t, φ t ∂(mix ε F t₀) = (1 - ε) * ∫ t, φ t ∂F + ε * φ t₀ := by
  unfold mix
  rw [integral_add_measure (hi.smul_measure (by simp))
    ((integrable_dirac' hm.stronglyMeasurable (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hm.stronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

end mix

/-! ### The product law moves by `O(ε)` in total variation -/

theorem prod_mono_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ μ' : Measure α}
    {ν ν' : Measure β} [SFinite ν] [SFinite ν'] (h1 : μ ≤ μ') (h2 : ν ≤ ν') :
    μ.prod ν ≤ μ'.prod ν' := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.prod_apply hS, Measure.prod_apply hS]
  exact lintegral_mono' h1 fun x => h2 _

theorem iid_smul_le {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {r : NNReal}
    (h : r • F ≤ G) (n : ℕ) : r ^ n • iid n F ≤ iid n G := by
  induction n with
  | zero =>
    simp only [pow_zero, one_smul]
    unfold iid
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    have e : ∀ H : Measure ℝ, IsProbabilityMeasure H → iid (n + 1) H =
        (H.prod (iid n H)).map (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm := by
      intro H _
      exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => H) 0).symm _).map_eq.symm
    rw [e F inferInstance, e G inferInstance]
    have h2 : r ^ (n + 1) • F.prod (iid n F) ≤ G.prod (iid n G) := by
      have h3 := prod_mono_measure (show (r : ENNReal) • F ≤ G from h)
        (show ((r ^ n : NNReal) : ENNReal) • iid n F ≤ iid n G from ih)
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.coe_mul,
        ← pow_succ'] at h3
      exact h3
    rw [← Measure.map_smul]
    exact Measure.map_mono h2 (MeasurableEquiv.measurable _)

/-- Replacing `F` by `(1-ε)F+εδ` in all coordinates changes a bounded expectation by at most
`2nεB`. -/
theorem iid_mix_close {F : Measure ℝ} {ε t₀ B : ℝ} (hF : IsLaw a b F) (ht₀ : t₀ ∈ Set.Icc a b)
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hB : ∀ v ∈ box n a b, |g v| ≤ B) :
    |∫ v, g v ∂(iid n (mix ε F t₀)) - ∫ v, g v ∂(iid n F)| ≤ 2 * n * ε * B := by
  have hF' := isLaw_mix hF ht₀ h0 h1
  haveI := hF.prob
  haveI := hF'.prob
  set r : NNReal := Real.toNNReal (1 - ε)
  have hr : (r : ℝ) = 1 - ε := Real.coe_toNNReal _ (by linarith)
  have hle : r • F ≤ mix ε F t₀ := by
    unfold mix; exact Measure.le_add_right le_rfl
  have h2 := iid_smul_le hle n
  set P := iid n F
  set Q := iid n (mix ε F t₀)
  haveI : IsFiniteMeasure (r ^ n • P) := inferInstance
  have hadd : Q - r ^ n • P + r ^ n • P = Q := Measure.sub_add_cancel_of_le h2
  set ρ := Q - r ^ n • P
  haveI : IsFiniteMeasure ρ := isFiniteMeasure_of_le Q Measure.sub_le
  have hbQ : ∀ᵐ v ∂Q, |g v| ≤ B := hF'.ae_box.mono hB
  have hbP : ∀ᵐ v ∂P, |g v| ≤ B := hF.ae_box.mono hB
  have hbρ : ∀ᵐ v ∂ρ, |g v| ≤ B := (Measure.absolutelyContinuous_of_le Measure.sub_le).ae_le hbQ
  have iP : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable B hbP
  have iρ : Integrable g ρ := Integrable.of_bound hg.aestronglyMeasurable B hbρ
  have hr1 : ((r ^ n : NNReal) : ℝ) = (1 - ε) ^ n := by push_cast; rw [hr]
  have e1 : ∫ v, g v ∂Q = ∫ v, g v ∂ρ + (1 - ε) ^ n * ∫ v, g v ∂P := by
    rw [← hadd, integral_add_measure iρ (iP.smul_measure_nnreal), integral_smul_nnreal_measure,
      NNReal.smul_def, hr1, smul_eq_mul]
  have hm : ρ.real univ = 1 - (1 - ε) ^ n := by
    have h3 : Q.real univ = ρ.real univ + (r ^ n • P).real univ := by
      conv_lhs => rw [← hadd]
      exact measureReal_add_apply
    have h4 : (r ^ n • P).real univ = (1 - ε) ^ n := by
      rw [measureReal_nnreal_smul_apply, hr1, probReal_univ, mul_one]
    rw [h4, probReal_univ] at h3; linarith
  have hB0 : 0 ≤ B := by
    obtain ⟨v, hv⟩ := hbP.exists
    exact (abs_nonneg _).trans hv
  have h5 : |∫ v, g v ∂ρ| ≤ B * (1 - (1 - ε) ^ n) := by
    rw [← hm]; exact norm_integral_le_of_norm_le_const (f := g) (μ := ρ) (C := B) hbρ
  have h6 : |∫ v, g v ∂P| ≤ B := by
    have := norm_integral_le_of_norm_le_const (f := g) (μ := P) (C := B) hbP
    simpa using this
  have h7 : 1 - (1 - ε) ^ n ≤ n * ε := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) n
    have e : (1 : ℝ) + -ε = 1 - ε := by ring
    rw [e] at this; linarith
  have h8 : 0 ≤ 1 - (1 - ε) ^ n := by
    have := pow_le_one₀ (n := n) (by linarith : (0 : ℝ) ≤ 1 - ε) (by linarith)
    linarith
  rw [e1]
  have e2 : ∫ v, g v ∂ρ + (1 - ε) ^ n * ∫ v, g v ∂P - ∫ v, g v ∂P =
      ∫ v, g v ∂ρ - (1 - (1 - ε) ^ n) * ∫ v, g v ∂P := by ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h8]
  have h9 := mul_le_mul_of_nonneg_left h6 h8
  have h10 := mul_le_mul_of_nonneg_right h7 hB0
  nlinarith

/-! ### Second-order expansion of `A` -/

theorem exists_taylor (hk : 1 ≤ k) : ∃ CA, 0 ≤ CA ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
    |A n k q' - A n k q - (q' - q) * (n * D n k q)| ≤ CA * (q' - q) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_bound (continuous_dD (n := n) (k := k))
  refine ⟨n * B, by positivity, fun q hq q' hq' => ?_⟩
  have hsub : uIcc q q' ⊆ Set.Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hq hq'
  have hD : ∀ z ∈ uIcc q q', ‖D n k z - D n k q‖ ≤ B * ‖z - q‖ := fun z hz =>
    (convex_uIcc q q').norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_D hk y).hasDerivWithinAt)
      (fun y hy => by rw [norm_neg]; exact hB y (hsub hy)) left_mem_uIcc hz
  have h1 := (convex_uIcc q q').norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => A n k z - z * (n * D n k q)) (C := n * (B * |q' - q|))
    (fun y _ => (((hasDerivAt_A y).sub ((hasDerivAt_id y).mul_const _)).hasDerivWithinAt))
    (fun y hy => ?_) left_mem_uIcc right_mem_uIcc
  · simp only [Real.norm_eq_abs] at h1
    have e : A n k q' - q' * (n * D n k q) - (A n k q - q * (n * D n k q)) =
        A n k q' - A n k q - (q' - q) * (n * D n k q) := by ring
    rw [e] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← sq_abs (q' - q)]; ring
  · have e : (n : ℝ) * D n k y - 1 * (n * D n k q) = n * (D n k y - D n k q) := by ring
    rw [e, norm_mul, Real.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((hD y hy).trans (mul_le_mul_of_nonneg_left ?_ hB0))
      (Nat.cast_nonneg n)
    exact abs_sub_left_of_mem_uIcc hy

/-- Derivative of first-best at `F` in the direction `δ_{t₀}-F`, divided by `n`. -/
noncomputable def dBench (n k : ℕ) (a b : ℝ) (F : Measure ℝ) (t₀ : ℝ) : ℝ :=
  ∫ z in a..b, D n k (tail F z) * ((if z < t₀ then 1 else 0) - tail F z)

theorem intervalIntegrable_dBench (F : Measure ℝ) [IsProbabilityMeasure F] (t₀ : ℝ) :
    IntervalIntegrable (fun z => D n k (tail F z) * ((if z < t₀ then 1 else 0) - tail F z))
      volume a b := by
  obtain ⟨B, hB0, hB⟩ := bdd_comp_tail F (continuous_D (n := n) (k := k))
  refine (intervalIntegrable_const (c := B)).mono_fun ?_ (Eventually.of_forall fun z => ?_)
  · exact ((continuous_D.measurable.comp (measurable_tail F)).mul
      ((Measurable.ite measurableSet_Iio measurable_const measurable_const).sub
        (measurable_tail F))).aestronglyMeasurable
  · beta_reduce
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB0]
    refine (mul_le_mul (hB z) ?_ (abs_nonneg _) hB0).trans (mul_one B).le
    have h1 := tail_nonneg F z
    have h2 := tail_le_one F z
    rw [abs_le]; split_ifs <;> constructor <;> linarith

theorem Bench_mix_ge (hab : a ≤ b) (hkn : k ≤ n) {CA : ℝ} (hCA0 : 0 ≤ CA)
    (hCA : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
      |A n k q' - A n k q - (q' - q) * (n * D n k q)| ≤ CA * (q' - q) ^ 2)
    {F : Measure ℝ} {ε t₀ : ℝ} (hF : IsLaw a b F) (ht₀ : t₀ ∈ Set.Icc a b) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Bench n k F + ε * (n * dBench n k a b F t₀) - CA * (b - a) * ε ^ 2 ≤ Bench n k (mix ε F t₀) := by
  have hF' := isLaw_mix hF ht₀ h0 h1
  haveI := hF.prob
  haveI := hF'.prob
  rw [Bench_eq hF hab hkn, Bench_eq hF' hab hkn, dBench]
  have i1 := intervalIntegrable_comp_tail F (continuous_A (n := n) (k := k)) a b
  have i2 := intervalIntegrable_comp_tail (mix ε F t₀) (continuous_A (n := n) (k := k)) a b
  have i3 := (intervalIntegrable_dBench (n := n) (k := k) (a := a) (b := b) F t₀).const_mul (ε * n)
  have hmono : ∫ z in a..b, (A n k (tail F z) + ε * n * (D n k (tail F z) *
      ((if z < t₀ then 1 else 0) - tail F z)) - CA * ε ^ 2) ≤ ∫ z in a..b, A n k (tail (mix ε F t₀) z) := by
    refine intervalIntegral.integral_mono_on hab ((i1.add i3).sub intervalIntegrable_const) i2 fun z _ => ?_
    have h2 := (abs_le.1 (hCA _ (tail_mem F z) _ (tail_mem (mix ε F t₀) z))).1
    rw [tail_mix hF h0 h1] at h2 ⊢
    set δ := (if z < t₀ then (1 : ℝ) else 0) - tail F z with hδ
    have h3 : δ ^ 2 ≤ 1 := by
      have h4 := tail_nonneg F z
      have h5 := tail_le_one F z
      rw [hδ]; split_ifs <;> nlinarith
    have h6 : CA * (ε * δ) ^ 2 ≤ CA * ε ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hCA0
      rw [mul_pow]; nlinarith [sq_nonneg ε]
    have e : tail F z + ε * δ - tail F z = ε * δ := by ring
    rw [e] at h2
    nlinarith
  rw [intervalIntegral.integral_sub (i1.add i3) intervalIntegrable_const,
    intervalIntegral.integral_add i1 i3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-! ### Residual payments -/

namespace Mechanism
variable (M : Mechanism n k a 1)

/-- Average service probability of a report `t` when rivals are drawn from `F`: the function `X` of
Section 4.4. -/
noncomputable def service (F : Measure ℝ) (t : ℝ) : ℝ := (∑ i, ∫ v, M.xi v i t ∂(iid n F)) / n

/-- The residual payment `R_i(t,w)` of Appendix B.3. -/
noncomputable def resid (c : ℝ) (v : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (t - c - (1 - c) * ({1} : Set ℝ).indicator (fun _ => 1) t) * M.xi v i t - ∫ z in a..t, M.xi v i z

theorem measurable_integral_xi_joint (i : Fin n) :
    Measurable fun z : (Fin n → ℝ) × ℝ => ∫ y in Set.Ioc a z.2, M.xi z.1 i y := by
  have h1 : (fun z : (Fin n → ℝ) × ℝ => ∫ y in Set.Ioc a z.2, M.xi z.1 i y) =
      fun z => ∫ y, (Set.Ioc a z.2).indicator (fun y => M.xi z.1 i y) y := by
    ext z; rw [integral_indicator measurableSet_Ioc]
  rw [h1]
  have h2 : StronglyMeasurable (Function.uncurry fun (z : (Fin n → ℝ) × ℝ) (y : ℝ) =>
      (Set.Ioc a z.2).indicator (fun y => M.xi z.1 i y) y) := by
    have h3 : (Function.uncurry fun (z : (Fin n → ℝ) × ℝ) (y : ℝ) =>
        (Set.Ioc a z.2).indicator (fun y => M.xi z.1 i y) y) =
        {p : ((Fin n → ℝ) × ℝ) × ℝ | a < p.2 ∧ p.2 ≤ p.1.2}.indicator
          fun p => M.xi p.1.1 i p.2 := by
      ext p; simp [Function.uncurry, Set.indicator]
    rw [h3]
    refine Measurable.stronglyMeasurable (Measurable.indicator ?_ ?_)
    · exact (M.measurable_xi_joint i).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  exact h2.integral_prod_right.measurable

theorem resid_eq_ioc (c : ℝ) (v : Fin n → ℝ) (i : Fin n) {t : ℝ} (ht : a ≤ t) : M.resid c v i t =
    (t - c - (1 - c) * ({1} : Set ℝ).indicator (fun _ => 1) t) * M.xi v i t
      - ∫ z in Set.Ioc a t, M.xi v i z := by
  rw [resid, intervalIntegral.integral_of_le ht]

theorem abs_resid_le (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hc : c < 1) {v : Fin n → ℝ} (hv : v ∈ box n a 1)
    (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc a 1) : |M.resid c v i t| ≤ 2 := by
  have h1 : |∫ z in a..t, M.xi v i z| ≤ 1 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t) (C := 1)
      (f := M.xi v i) fun z hz => by
        rw [uIoc_of_le ht.1] at hz
        exact M.abs_xi_le_one hv i ⟨hz.1.le, hz.2.trans ht.2⟩
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [one_mul, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2]
  have h2 : |t - c - (1 - c) * ({1} : Set ℝ).indicator (fun _ => 1) t| ≤ 1 := by
    by_cases h : t = 1
    · subst h; simp
    · simp only [Set.indicator, Set.mem_singleton_iff, h, if_false, mul_zero, sub_zero]
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h3 := M.abs_xi_le_one hv i ht
  unfold resid
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_nonneg (M.xi v i t)]

theorem measurable_resid_left (ha0 : 0 ≤ a) (c : ℝ) (i : Fin n) {t : ℝ} (ht : a ≤ t) :
    Measurable fun v => M.resid c v i t := by
  simp_rw [M.resid_eq_ioc c _ i ht]
  exact ((M.measurable_xi_left i t).const_mul _).sub
    ((M.measurable_integral_xi_joint i).comp (measurable_id.prodMk measurable_const))

/-- Revenue against any law, split into residual payments, sales and sales to ones. -/
theorem revR_eq_resid (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1) {F : Measure ℝ}
    (hF : IsLaw a 1 F) :
    M.revR ha1 F = (∑ i, ∫ v, (∫ t, M.resid c v i t ∂F) ∂(iid n F)) + c * M.sales F
      + (1 - c) * M.salesOne F := by
  haveI := hF.prob
  -- the residual as a function of the profile
  set f : Fin n → (Fin n → ℝ) → ℝ := fun i v => (M.normalize ha1).p v i - c * M.x v i -
    (1 - c) * (({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (v i) * M.x v i) with hf
  have hfi : ∀ i, Integrable (f i) (iid n F) := fun i =>
    ((M.integrable_normalize_p ha1 ha0 hF i).sub ((M.integrable_x hF i).const_mul c)).sub
      ((M.integrable_ind_x hF i).const_mul (1 - c))
  have h1 : ∀ i, ∫ v, (∫ t, M.resid c v i t ∂F) ∂(iid n F) = ∫ v, f i v ∂(iid n F) := by
    intro i
    rw [integral_update F (hfi i) i]
    refine integral_congr_ae (hF.ae_box.mono fun v hv => ?_)
    refine integral_congr_ae (hF.ae_mem.mono fun t ht => ?_)
    have h2 := M.normalize_p ha1 (box_update hv i ht) i
    rw [Function.update_self, M.xi_update] at h2
    simp only [hf]
    rw [h2, Function.update_self, resid]
    change _ = t * M.xi v i t - _ - c * M.xi v i t - (1 - c) * (_ * M.xi v i t)
    ring
  simp_rw [h1, hf]
  unfold revR sales salesOne
  rw [integral_finset_sum _ fun i _ => M.integrable_normalize_p ha1 ha0 hF i,
    integral_finset_sum _ fun i _ => M.integrable_x hF i,
    integral_finset_sum _ fun i _ => M.integrable_ind_x hF i, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub_sub (M.integrable_normalize_p ha1 ha0 hF i) ((M.integrable_x hF i).const_mul c)
      ((M.integrable_ind_x hF i).const_mul (1 - c)), integral_const_mul, integral_const_mul]
  ring

/-- Average residual in terms of the service probability. -/
theorem sum_resid {F : Measure ℝ} (hF : IsLaw a 1 F) (hn : 0 < n) (c : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc a 1) :
    ∑ i, ∫ v, M.resid c v i t ∂(iid n F) =
      n * ((t - c - (1 - c) * ({1} : Set ℝ).indicator (fun _ => 1) t) * M.service F t
        - ∫ z in a..t, M.service F z) := by
  haveI := hF.prob
  have ha1 : a ≤ 1 := ht.1.trans ht.2
  have haI : a ∈ Set.Icc a 1 := ⟨le_rfl, ha1⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- Fubini for each buyer
  have hbd : ∀ i, ∀ᵐ p : (Fin n → ℝ) × ℝ ∂((iid n F).prod (volume.restrict (Set.Ioc a t))),
      ‖M.xi p.1 i p.2‖ ≤ 1 := by
    intro i
    have h1 : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂((iid n F).prod (volume.restrict (Set.Ioc a t))),
        p.1 ∈ box n a 1 := Measure.quasiMeasurePreserving_fst.ae hF.ae_box
    have h2 : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂((iid n F).prod (volume.restrict (Set.Ioc a t))),
        p.2 ∈ Set.Ioc a t := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1, h2] with p hp1 hp2
    exact M.abs_xi_le_one hp1 i ⟨hp2.1.le, hp2.2.trans ht.2⟩
  have hint : ∀ i, Integrable (fun p : (Fin n → ℝ) × ℝ => M.xi p.1 i p.2)
      ((iid n F).prod (volume.restrict (Set.Ioc a t))) := fun i =>
    Integrable.of_bound (M.measurable_xi_joint i).aestronglyMeasurable 1 (hbd i)
  have hsw : ∀ i, ∫ v, (∫ z in a..t, M.xi v i z) ∂(iid n F) =
      ∫ z in a..t, (∫ v, M.xi v i z ∂(iid n F)) := by
    intro i
    simp_rw [intervalIntegral.integral_of_le ht.1]
    exact integral_integral_swap (hint i)
  have hii : ∀ i, IntervalIntegrable (fun z => ∫ v, M.xi v i z ∂(iid n F)) volume a t := fun i => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact (hint i).integral_prod_right
  have h3 : ∀ i, ∫ v, M.resid c v i t ∂(iid n F) =
      (t - c - (1 - c) * ({1} : Set ℝ).indicator (fun _ => 1) t) * ∫ v, M.xi v i t ∂(iid n F)
        - ∫ z in a..t, (∫ v, M.xi v i z ∂(iid n F)) := by
    intro i
    unfold resid
    rw [integral_sub ((M.integrable_xi_left hF i ht).const_mul _) (M.integrable_integral_xi hF i haI ht ht.1),
      integral_const_mul, hsw i]
  simp_rw [h3]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← intervalIntegral.integral_finset_sum fun i _ => hii i]
  unfold service
  rw [intervalIntegral.integral_div]
  field_simp

/-- Against `F⋆` the residual payment integrates to `-∫_d^u ξ`. -/
theorem integral_resid_erLaw (hx : 0 < x) (hx1 : x ≤ 1) (hc : c < 1) (ha : a ≤ erU x c)
    {v : Fin n → ℝ} (hv : v ∈ box n a 1) (i : Fin n) :
    ∫ t, M.resid c v i t ∂(erLaw x c) = -∫ t in a..(erU x c), M.xi v i t ∧
      Integrable (fun t => M.resid c v i t) (erLaw x c) := by
  have hF := isLaw_erLaw hx hx1 hc ha
  haveI := hF.prob
  have hu := erU_le_one (c := c) hx1 hc
  have ha1 := ha.trans hu
  have h1 := identity_erLaw hx hx1 hc ha (M.measurable_xi v i) (fun z hz => M.abs_xi_le_one hv i hz)
  have mx := M.measurable_xi v i
  have hb : ∀ᵐ t ∂(erLaw x c), |M.xi v i t| ≤ 1 := hF.ae_mem.mono fun t ht => M.abs_xi_le_one hv i ht
  have ix : Integrable (M.xi v i) (erLaw x c) := Integrable.of_bound mx.aestronglyMeasurable 1 hb
  have mind : Measurable (({1} : Set ℝ).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (measurableSet_singleton 1)
  have i1 : Integrable (fun t => ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * M.xi v i t)
      (erLaw x c) := by
    refine ix.mono (mind.mul mx).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    by_cases h : t = 1 <;> simp [Set.indicator, h]
  have mI : Measurable fun t => ∫ y in Set.Ioc a t, M.xi v i y :=
    (M.measurable_integral_xi_joint i).comp (measurable_const.prodMk measurable_id)
  have i2 : Integrable (fun t => t * M.xi v i t - ∫ z in a..t, M.xi v i z) (erLaw x c) := by
    refine Integrable.of_bound (C := |a| + 1 + (1 - a)) ?_ ?_
    · have h2 : (fun t => t * M.xi v i t - ∫ y in Set.Ioc a t, M.xi v i y) =ᵐ[erLaw x c]
          fun t => t * M.xi v i t - ∫ z in a..t, M.xi v i z :=
        hF.ae_mem.mono fun t ht => by beta_reduce; rw [intervalIntegral.integral_of_le ht.1]
      exact ((measurable_id.mul mx).sub mI).aestronglyMeasurable.congr h2
    · filter_upwards [hF.ae_mem, hb] with t ht hbt
      refine (norm_sub_le _ _).trans ?_
      have h3 : ‖∫ z in a..t, M.xi v i z‖ ≤ 1 * |t - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => by
          rw [uIoc_of_le ht.1] at hz
          exact M.abs_xi_le_one hv i ⟨hz.1.le, hz.2.trans ht.2⟩
      rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h3
      have h4 : |t| ≤ |a| + 1 := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le a, abs_nonneg a, ht.1, ht.2]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [ht.2, abs_nonneg t, abs_nonneg (M.xi v i t)]
  have e : (fun t => M.resid c v i t) = fun t => (t * M.xi v i t - ∫ z in a..t, M.xi v i z)
      - c * M.xi v i t - (1 - c) * (({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * M.xi v i t) := by
    ext t; unfold resid; ring
  refine ⟨?_, ?_⟩
  · rw [e, integral_sub_sub i2 (ix.const_mul c) (i1.const_mul _), h1, integral_const_mul, integral_const_mul]
    have h5 : ∫ t, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * M.xi v i t ∂(erLaw x c) =
        x * M.xi v i 1 := by
      have : ∀ t, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * M.xi v i t =
          ({1} : Set ℝ).indicator (fun _ => M.xi v i 1) t := by
        intro t; by_cases h : t = 1
        · subst h; simp
        · simp [Set.indicator, h]
      simp_rw [this]
      rw [integral_indicator_const _ (measurableSet_singleton 1), erLaw_atom hx hx1 hc, smul_eq_mul]
    rw [h5]; ring
  · rw [e]; exact (i2.sub (ix.const_mul c)).sub (i1.const_mul _)

end Mechanism

/-- First variation of the loss bound at `F⋆` in the direction `δ_{t₀}`, per buyer. -/
noncomputable def firstVar (n k : ℕ) (lam a x c : ℝ) (X : ℝ → ℝ) (t₀ : ℝ) : ℝ :=
  lam * dBench n k a 1 (erLaw x c) t₀
    - (1 - c) * D n k x * (({1} : Set ℝ).indicator (fun _ => 1) t₀ - x)
    - ((t₀ - c - (1 - c) * ({1} : Set ℝ).indicator (fun _ => 1) t₀) * X t₀ - ∫ z in a..t₀, X z)

/-- **Uniform perturbation bound** (the content of (B-7) for one-sided perturbations): for some
constant `C` and *all* mechanisms, the loss at `(1-ε)F⋆+εδ_{t₀}` is at least
`Ψ + nε·firstVar - Cε²`. -/
theorem first_variation (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (hx : 0 < x)
    (hx1 : x ≤ 1) (hc0 : 0 ≤ c) (hc : c < 1) (ha : a ≤ erU x c) :
    ∃ K, 0 ≤ K ∧ ∀ (M : Mechanism n k a 1), ∀ t₀ ∈ Set.Icc a 1, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      ((psi n k lam x c + ε * (n * firstVar n k lam a x c (M.service (erLaw x c)) t₀)
        - K * ε ^ 2 : ℝ) : EReal) ≤ loss lam M (mix ε (erLaw x c) t₀) := by
  obtain ⟨CA, hCA0, hCA⟩ := exists_taylor (n := n) hk
  have hF := isLaw_erLaw hx hx1 hc ha
  have ha1 : a ≤ 1 := ha.trans (erU_le_one hx1 hc)
  haveI := hF.prob
  have hn : 0 < n := by omega
  refine ⟨lam * (CA * (1 - a)) + (1 - c) * CA + n * (2 * n * 2), ?_, fun M t₀ ht₀ ε hε => ?_⟩
  · have h1 : 0 ≤ lam * (CA * (1 - a)) := mul_nonneg hlam.le (mul_nonneg hCA0 (sub_nonneg.2 ha1))
    have h2 : 0 ≤ (1 - c) * CA := mul_nonneg (sub_pos.2 hc).le hCA0
    positivity
  set F := erLaw x c with hFdef
  have hF' := isLaw_mix hF ht₀ hε.1 hε.2
  haveI := hF'.prob
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (M.le_loss ha1 ha0 lam hF')
  -- first best
  have a1 := Bench_mix_ge ha1 hkn.le hCA0 hCA hF ht₀ hε.1 hε.2
  have a2 : Bench n k F = c * k + (1 - c) * W n k x := Bench_erLaw hx hx1 hc hkn.le ha
  -- capacity terms
  have b1 : M.sales (mix ε F t₀) ≤ k := M.sales_le hF'
  have b2 := M.salesOne_le hF'
  rw [mix_real hF hε.1 hε.2 (measurableSet_singleton 1), hFdef, erLaw_atom hx hx1 hc] at b2
  set o := ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t₀ with ho
  have ho01 : o ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ho]; by_cases h : t₀ = 1 <;> simp [Set.indicator, h]
  have hq' : (1 - ε) * x + ε * o ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (by linarith [hε.2]) hx.le) (mul_nonneg hε.1 ho01.1)
    · nlinarith [hε.1, hε.2, ho01.2, mul_le_mul_of_nonneg_left hx1 (sub_nonneg.2 hε.2),
        mul_le_mul_of_nonneg_left ho01.2 hε.1]
  have b3 := (abs_le.1 (hCA x ⟨hx.le, hx1⟩ _ hq')).2
  have e1 : (1 - ε) * x + ε * o - x = ε * (o - x) := by ring
  rw [e1] at b3
  have b4 : CA * (ε * (o - x)) ^ 2 ≤ CA * ε ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hCA0
    have : (o - x) ^ 2 ≤ 1 := by nlinarith [ho01.1, ho01.2]
    rw [mul_pow]; nlinarith [sq_nonneg ε]
  -- residual terms
  have c1 : ∀ i, ∫ v, (∫ t, M.resid c v i t ∂(mix ε F t₀)) ∂(iid n (mix ε F t₀)) ≤
      ε * ∫ v, M.resid c v i t₀ ∂(iid n F) + ε * (2 * n * ε * 2) := by
    intro i
    have hR := M.measurable_resid_left ha0 c i ht₀.1
    have hRb : ∀ v ∈ box n a 1, |M.resid c v i t₀| ≤ 2 := fun v hv =>
      M.abs_resid_le ha0 hc0 hc hv i ht₀
    have hRi : Integrable (fun v => M.resid c v i t₀) (iid n (mix ε F t₀)) :=
      Integrable.of_bound hR.aestronglyMeasurable 2 (hF'.ae_box.mono hRb)
    have hin : ∀ᵐ v ∂(iid n (mix ε F t₀)), ∫ t, M.resid c v i t ∂(mix ε F t₀) ≤
        ε * M.resid c v i t₀ := by
      filter_upwards [hF'.ae_box] with v hv
      obtain ⟨h1, h2⟩ := M.integral_resid_erLaw hx hx1 hc ha hv i
      -- the residual agrees on `[a,1]` with a measurable function
      set g : ℝ → ℝ := fun t => (t - c - (1 - c) * ({1} : Set ℝ).indicator (fun _ => 1) t) *
        M.xi v i t - ∫ z in Set.Ioc a t, M.xi v i z with hg
      have mg : Measurable g := by
        have mind : Measurable (({1} : Set ℝ).indicator (fun _ => (1 : ℝ))) :=
          measurable_const.indicator (measurableSet_singleton 1)
        exact ((((measurable_id.sub_const c).sub (mind.const_mul _))).mul (M.measurable_xi v i)).sub
          ((M.measurable_integral_xi_joint i).comp (measurable_const.prodMk measurable_id))
      have eg : ∀ t ∈ Set.Icc a 1, M.resid c v i t = g t := fun t ht => M.resid_eq_ioc c v i ht.1
      have h3 : ∫ t, M.resid c v i t ∂(mix ε F t₀) = ∫ t, g t ∂(mix ε F t₀) :=
        integral_congr_ae (hF'.ae_mem.mono eg)
      have h4 : (fun t => M.resid c v i t) =ᵐ[F] g := hF.ae_mem.mono eg
      rw [h3, integral_mix hε.1 hε.2 mg (h2.congr h4), ← integral_congr_ae h4, h1, eg t₀ ht₀]
      have h5 : 0 ≤ ∫ t in a..(erU x c), M.xi v i t := intervalIntegral.integral_nonneg ha fun t ht =>
        M.xi_nonneg hv i ⟨ht.1, ht.2.trans (erU_le_one hx1 hc)⟩
      nlinarith [mul_nonneg (sub_nonneg.2 hε.2) h5]
    have h6 : ∫ v, (∫ t, M.resid c v i t ∂(mix ε F t₀)) ∂(iid n (mix ε F t₀)) ≤
        ∫ v, ε * M.resid c v i t₀ ∂(iid n (mix ε F t₀)) := by
      by_cases hi : Integrable (fun v => ∫ t, M.resid c v i t ∂(mix ε F t₀)) (iid n (mix ε F t₀))
      · exact integral_mono_ae hi (hRi.const_mul _) hin
      · -- not needed: the inner integral is integrable
        exfalso; apply hi
        have mind : Measurable (({1} : Set ℝ).indicator (fun _ => (1 : ℝ))) :=
          measurable_const.indicator (measurableSet_singleton 1)
        set g : (Fin n → ℝ) × ℝ → ℝ := fun z => (z.2 - c - (1 - c) *
          ({1} : Set ℝ).indicator (fun _ => 1) z.2) * M.xi z.1 i z.2 -
            ∫ y in Set.Ioc a z.2, M.xi z.1 i y with hg
        have mg : Measurable g := by
          refine Measurable.sub (Measurable.mul ?_ (M.measurable_xi_joint i))
            (M.measurable_integral_xi_joint i)
          exact (measurable_snd.sub_const c).sub ((mind.comp measurable_snd).const_mul _)
        refine Integrable.of_bound (C := 2) ?_ ?_
        · refine (mg.stronglyMeasurable.integral_prod_right' (ν := mix ε F t₀)).aestronglyMeasurable.congr ?_
          refine Eventually.of_forall fun v => integral_congr_ae (hF'.ae_mem.mono fun t ht => ?_)
          exact (M.resid_eq_ioc c v i ht.1).symm
        · filter_upwards [hF'.ae_box] with v hv
          have := norm_integral_le_of_norm_le_const (μ := mix ε F t₀) (C := 2)
            (f := fun t => M.resid c v i t)
            (hF'.ae_mem.mono fun t ht => M.abs_resid_le ha0 hc0 hc hv i ht)
          simpa using this
    rw [integral_const_mul] at h6
    have h7 := (abs_le.1 (iid_mix_close (n := n) hF ht₀ hε.1 hε.2 hR hRb)).2
    have h8 := mul_le_mul_of_nonneg_left h7 hε.1
    nlinarith
  have c2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => c1 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, M.sum_resid hF hn c ht₀, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at c2
  have c3 := M.revR_eq_resid ha0 ha1 c hc0 hc hF'
  have d1 := mul_le_mul_of_nonneg_left b1 hc0
  have d2 := mul_le_mul_of_nonneg_left (b2.trans (by linarith :
    A n k ((1 - ε) * x + ε * o) ≤ A n k x + ε * (o - x) * (n * D n k x) + CA * ε ^ 2)) (sub_pos.2 hc).le
  have d3 := mul_le_mul_of_nonneg_left a1 hlam.le
  rw [c3]
  rw [a2] at d3
  unfold firstVar psi
  rw [← ho]
  linarith

end RMUA
