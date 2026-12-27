import RobustMultiUnitAuctions.Statics

/-!
# First variation of the loss of a fixed lottery (used in Appendices B.3 and C.2)

If `F` is a worst law for a lottery, then moving a little mass of `F` to any point `t₀` cannot raise
the loss. The first variation `lotVar` is therefore nonpositive everywhere. Its average under `F` is
zero, so it vanishes `F`-almost surely.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b x c lam : ℝ}

/-- Second-order expansion on `[0,1]`, with a uniform constant. -/
theorem taylor_generic {f f' f'' : ℝ → ℝ} (h1 : ∀ q, HasDerivAt f (f' q) q)
    (h2 : ∀ q, HasDerivAt f' (f'' q) q) (hc : Continuous f'') :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
      |f q' - f q - (q' - q) * f' q| ≤ C * (q' - q) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_bound hc
  refine ⟨B, hB0, fun q hq q' hq' => ?_⟩
  have hsub : uIcc q q' ⊆ Set.Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hq hq'
  have hD : ∀ z ∈ uIcc q q', ‖f' z - f' q‖ ≤ B * ‖z - q‖ := fun z hz =>
    (convex_uIcc q q').norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (h2 y).hasDerivWithinAt) (fun y hy => hB y (hsub hy)) left_mem_uIcc hz
  have h3 := (convex_uIcc q q').norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => f z - z * f' q) (C := B * |q' - q|)
    (fun y _ => (((h1 y).sub ((hasDerivAt_id y).mul_const _)).hasDerivWithinAt))
    (fun y hy => ?_) left_mem_uIcc right_mem_uIcc
  · simp only [Real.norm_eq_abs] at h3
    have e : f q' - q' * f' q - (f q - q * f' q) = f q' - f q - (q' - q) * f' q := by ring
    rw [e] at h3
    refine h3.trans (le_of_eq ?_)
    rw [← sq_abs (q' - q)]; ring
  · have e : f' y - 1 * f' q = f' y - f' q := by ring
    rw [e]
    refine (hD y hy).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    exact abs_sub_left_of_mem_uIcc hy

/-- `A_P'` as a polynomial. -/
noncomputable def dAP (n k : ℕ) (q : ℝ) : ℝ :=
  n * binE (n - 1) (fun j => bfun n k (j + 1) - bfun n k j) q
/-- `C'(q)=n k P_k(q)`. -/
noncomputable def dC (n k : ℕ) (q : ℝ) : ℝ := n * (k * binP (n - 1) k q)

theorem continuous_dAP : Continuous (dAP n k) := (continuous_binE _ _).const_mul _
theorem continuous_dC : Continuous (dC n k) := ((continuous_binP _ _).const_mul _).const_mul _

theorem taylor_binE (m : ℕ) (g : ℕ → ℝ) : ∃ C, 0 ≤ C ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1,
    ∀ q' ∈ Set.Icc (0 : ℝ) 1, |binE m g q' - binE m g q -
      (q' - q) * (m * binE (m - 1) (fun j => g (j + 1) - g j) q)| ≤ C * (q' - q) ^ 2 :=
  taylor_generic (fun q => hasDerivAt_binE m g q)
    (fun q => (hasDerivAt_binE (m - 1) _ q).const_mul (m : ℝ))
    (((continuous_binE _ _).const_mul _).const_mul _)

theorem hasDerivAt_AP' (q : ℝ) : HasDerivAt (AP n k) (dAP n k q) q := hasDerivAt_binE n _ q

theorem dAP_eq (hkn : k ≤ n) (hn : 1 ≤ n) {q : ℝ} (hq : q < 1) :
    dAP n k q = n * J n k q / (1 - q) ^ 2 := (hasDerivAt_AP' q).unique (hasDerivAt_AP hkn hn hq)

theorem taylor_A : ∃ C, 0 ≤ C ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
    |A n k q' - A n k q - (q' - q) * (n * D n k q)| ≤ C * (q' - q) ^ 2 := by
  obtain ⟨C, h0, h⟩ := taylor_binE n fun j => ((min j k : ℕ) : ℝ)
  refine ⟨C, h0, fun q hq q' hq' => ?_⟩
  have e := (hasDerivAt_binE n (fun j => ((min j k : ℕ) : ℝ)) q).unique (hasDerivAt_A (n := n) (k := k) q)
  have := h q hq q' hq'
  rw [e] at this; exact this

theorem taylor_C : ∃ C', 0 ≤ C' ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
    |C n k q' - C n k q - (q' - q) * dC n k q| ≤ C' * (q' - q) ^ 2 := by
  have h2 : ∀ q, HasDerivAt (fun q => (k : ℝ) * ((n : ℝ) *
      binE (n - 1) (fun j => (if k < j + 1 then (1 : ℝ) else 0) - if k < j then 1 else 0) q))
      ((k : ℝ) * ((n : ℝ) * (((n - 1 : ℕ) : ℝ) * binE (n - 1 - 1) (fun j =>
        ((if k < j + 1 + 1 then (1 : ℝ) else 0) - if k < j + 1 then 1 else 0) -
          ((if k < j + 1 then (1 : ℝ) else 0) - if k < j then 1 else 0)) q))) q := fun q =>
    ((hasDerivAt_binE (n - 1) _ q).const_mul _).const_mul _
  obtain ⟨C', h0, h⟩ := taylor_generic (fun q => (hasDerivAt_binE n
    (fun j => if k < j then (1 : ℝ) else 0) q).const_mul (k : ℝ)) h2
    ((((continuous_binE _ _).const_mul _).const_mul _).const_mul _)
  refine ⟨C', h0, fun q hq q' hq' => ?_⟩
  have e := ((hasDerivAt_binE n (fun j => if k < j then (1 : ℝ) else 0) q).const_mul (k : ℝ)).unique
    (hasDerivAt_C (n := n) (k := k) q)
  have := h q hq q' hq'
  rw [e] at this; exact this

theorem taylor_AP : ∃ C, 0 ≤ C ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
    |AP n k q' - AP n k q - (q' - q) * dAP n k q| ≤ C * (q' - q) ^ 2 := taylor_binE n _

/-! ### One term of the loss -/

/-- First variation of `∫ w(z) f(F(E z)) dμ` in the direction `δ_{t₀}-F`, when `φ=f'`. -/
noncomputable def vt (μ : Measure ℝ) (w φ : ℝ → ℝ) (E : ℝ → Set ℝ) (F : Measure ℝ) (t₀ : ℝ) : ℝ :=
  ∫ z, w z * φ (F.real (E z)) * ((E z).indicator (fun _ => 1) t₀ - F.real (E z)) ∂μ

section term
variable {μ F : Measure ℝ} [IsFiniteMeasure μ] {w f φ : ℝ → ℝ} {E : ℝ → Set ℝ} {W : ℝ}

/-- Regularity of the family of events. -/
structure GoodE (E : ℝ → Set ℝ) : Prop where
  meas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ E p.1}

theorem goodE_Ioi : GoodE Set.Ioi := ⟨measurableSet_lt measurable_fst measurable_snd⟩
theorem goodE_Ici : GoodE Set.Ici := ⟨measurableSet_le measurable_fst measurable_snd⟩

theorem GoodE.sec (hE : GoodE E) (z : ℝ) : MeasurableSet (E z) :=
  (measurable_const.prodMk measurable_id : Measurable fun t : ℝ => (z, t)) hE.meas

theorem GoodE.meas_real (hE : GoodE E) (F : Measure ℝ) [IsProbabilityMeasure F] :
    Measurable fun z => F.real (E z) := (measurable_measure_prodMk_left hE.meas).ennreal_toReal

theorem GoodE.meas_ind (hE : GoodE E) (t₀ : ℝ) :
    Measurable fun z => (E z).indicator (fun _ => (1 : ℝ)) t₀ := by
  have h1 : MeasurableSet {z | t₀ ∈ E z} :=
    (measurable_id.prodMk measurable_const : Measurable fun z : ℝ => (z, t₀)) hE.meas
  exact measurable_const.indicator h1

theorem ind_mem (S : Set ℝ) (t : ℝ) : S.indicator (fun _ => (1 : ℝ)) t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : t ∈ S <;> simp [h]

theorem dir_le (F : Measure ℝ) [IsProbabilityMeasure F] (S : Set ℝ) (t : ℝ) :
    |S.indicator (fun _ => (1 : ℝ)) t - F.real S| ≤ 1 := by
  have h1 := ind_mem S t
  have h2 : F.real S ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem integrable_term (hw : Measurable w) (hW : ∀ᵐ z ∂μ, |w z| ≤ W) (hf : Continuous f)
    (hE : GoodE E) (F : Measure ℝ) [IsProbabilityMeasure F] :
    Integrable (fun z => w z * f (F.real (E z))) μ := by
  obtain ⟨B, hB0, hB⟩ := exists_bound hf
  refine Integrable.of_bound (C := W * B)
    (hw.mul (hf.measurable.comp (hE.meas_real F))).aestronglyMeasurable ?_
  filter_upwards [hW] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hz (hB _ ⟨measureReal_nonneg, measureReal_le_one⟩) (abs_nonneg _)
    ((abs_nonneg _).trans hz)

theorem integrable_vt (hw : Measurable w) (hW : ∀ᵐ z ∂μ, |w z| ≤ W) (hφ : Continuous φ)
    (hE : GoodE E) (F : Measure ℝ) [IsProbabilityMeasure F] (t₀ : ℝ) :
    Integrable (fun z => w z * φ (F.real (E z)) *
      ((E z).indicator (fun _ => 1) t₀ - F.real (E z))) μ := by
  refine (integrable_term hw hW hφ hE F).mul_bdd (c := 1)
    ((hE.meas_ind t₀).sub (hE.meas_real F)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  exact dir_le F _ _

/-- Expansion of one term. -/
theorem vt_expand (hw : Measurable w) (hW : ∀ᵐ z ∂μ, |w z| ≤ W) (hf : Continuous f)
    (hφ : Continuous φ) (hE : GoodE E) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
      |f q' - f q - (q' - q) * φ q| ≤ C * (q' - q) ^ 2)
    (hF : IsLaw a b F) {t₀ ε : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    |∫ z, w z * f ((mix ε F t₀).real (E z)) ∂μ - ∫ z, w z * f (F.real (E z)) ∂μ -
      ε * vt μ w φ E F t₀| ≤ W * C * μ.real univ * ε ^ 2 := by
  haveI := hF.prob
  haveI := (isLaw_mix hF ht₀ h0 h1).prob
  have i1 := integrable_term hw hW hf hE (mix ε F t₀)
  have i2 := integrable_term hw hW hf hE F
  have i3 := (integrable_vt hw hW hφ hE F t₀).const_mul ε
  unfold vt
  rw [← integral_const_mul, ← integral_sub_sub i1 i2 i3]
  have h9 : ∀ x : ℝ, x ≤ W * C * ε ^ 2 * μ.real univ → x ≤ W * C * μ.real univ * ε ^ 2 := fun x hx => by
    linarith
  refine h9 _ ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (C := W * C * ε ^ 2) ?_
  filter_upwards [hW] with z hz
  set q := F.real (E z)
  set δ := (E z).indicator (fun _ => (1 : ℝ)) t₀ - q with hδ
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have e : (mix ε F t₀).real (E z) = q + ε * δ := by
    rw [mix_real hF h0 h1 (hE.sec z)]; simp only [hδ]; ring
  have hq' : q + ε * δ ∈ Set.Icc (0 : ℝ) 1 := e ▸ ⟨measureReal_nonneg, measureReal_le_one⟩
  have h3 := hC q hq _ hq'
  rw [e]
  have e2 : w z * f (q + ε * δ) - w z * f q - ε * (w z * φ q * δ) =
      w z * (f (q + ε * δ) - f q - (q + ε * δ - q) * φ q) := by ring
  rw [e2, Real.norm_eq_abs, abs_mul]
  have h4 : (q + ε * δ - q) ^ 2 ≤ ε ^ 2 := by
    have := dir_le F (E z) t₀
    rw [← sq_le_one_iff_abs_le_one] at this
    have h5 : (q + ε * δ - q) ^ 2 = ε ^ 2 * δ ^ 2 := by ring
    rw [h5]; exact mul_le_of_le_one_right (sq_nonneg _) this
  calc _ ≤ W * (C * ε ^ 2) := mul_le_mul hz (h3.trans (mul_le_mul_of_nonneg_left h4 hC0))
        (abs_nonneg _) ((abs_nonneg _).trans hz)
    _ = _ := by ring

theorem vt_joint (hw : Measurable w) (hW : ∀ᵐ z ∂μ, |w z| ≤ W) (hφ : Continuous φ)
    (hE : GoodE E) (F : Measure ℝ) [IsProbabilityMeasure F] :
    Integrable (fun p : ℝ × ℝ => w p.1 * φ (F.real (E p.1)) *
      ((E p.1).indicator (fun _ => 1) p.2 - F.real (E p.1))) (μ.prod F) := by
  have h1 := (integrable_term hw hW hφ hE F).comp_fst (ν := F)
  refine h1.mul_bdd (c := 1) ?_ (Eventually.of_forall fun z => dir_le F _ _)
  refine (Measurable.sub ?_ ((hE.meas_real F).comp measurable_fst)).aestronglyMeasurable
  exact measurable_const.indicator hE.meas

theorem integrable_vt_F (hw : Measurable w) (hW : ∀ᵐ z ∂μ, |w z| ≤ W) (hφ : Continuous φ)
    (hE : GoodE E) (F : Measure ℝ) [IsProbabilityMeasure F] :
    Integrable (fun t₀ => vt μ w φ E F t₀) F := (vt_joint hw hW hφ hE F).integral_prod_right

/-- The variation averages to zero. -/
theorem integral_vt (hw : Measurable w) (hW : ∀ᵐ z ∂μ, |w z| ≤ W) (hφ : Continuous φ)
    (hE : GoodE E) (F : Measure ℝ) [IsProbabilityMeasure F] :
    ∫ t₀, vt μ w φ E F t₀ ∂F = 0 := by
  unfold vt
  rw [← integral_integral_swap (f := fun z t₀ => w z * φ (F.real (E z)) *
      ((E z).indicator (fun _ => 1) t₀ - F.real (E z))) (vt_joint hw hW hφ hE F)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [integral_const_mul, integral_sub ((integrable_const _).indicator (hE.sec z)) (integrable_const _),
    integral_indicator_const _ (hE.sec z)]
  simp

end term

/-! ### The first variation of the loss of a lottery -/

/-- First variation of `lotLoss` in the direction `δ_{t₀}-F`. -/
noncomputable def lotVar (n k : ℕ) (a b lam : ℝ) (ℓ : Lottery a b) (F : Measure ℝ) (t₀ : ℝ) : ℝ :=
  vt (volume.restrict (Set.Ioc a b)) (fun _ => lam) (fun q => n * D n k q) Set.Ioi F t₀
  - vt (volume.restrict (Set.Ioc a b)) ℓ.cdf (dC n k) Set.Ioi F t₀
  - vt ℓ.KV id (fun q => n * D n k q) Set.Ici F t₀
  - vt ℓ.KP (fun s => s - a) (dAP n k) Set.Ici F t₀

section lv
variable (ℓ : Lottery a b) {F : Measure ℝ}

theorem Lottery.cdf_mono : Monotone ℓ.cdf := fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)
theorem Lottery.cdf_mem (t : ℝ) : ℓ.cdf t ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

theorem bd_cdf (μ : Measure ℝ) : ∀ᵐ z ∂μ, |ℓ.cdf z| ≤ 1 := Eventually.of_forall fun z => by
  rw [abs_of_nonneg (ℓ.cdf_mem z).1]; exact (ℓ.cdf_mem z).2
theorem bd_id : ∀ᵐ z ∂ℓ.KV, |id z| ≤ max |a| |b| := ℓ.suppV.mono fun z hz => abs_le_max_abs_abs hz.1 hz.2
theorem bd_sub : ∀ᵐ z ∂ℓ.KP, |z - a| ≤ b - a := ℓ.suppP.mono fun z hz => by
  rw [abs_of_nonneg (sub_nonneg.2 hz.1)]; linarith [hz.2]

theorem continuous_nD : Continuous fun q => (n : ℝ) * D n k q := continuous_D.const_mul _

theorem lotLoss_terms (hab : a ≤ b) (hkn : k ≤ n) (hF : IsLaw a b F) :
    lotLoss n k a b lam ℓ F = k * a * (lam - ℓ.KP.real univ)
      + (∫ z, lam * A n k (F.real (Set.Ioi z)) ∂(volume.restrict (Set.Ioc a b)))
      - (∫ z, ℓ.cdf z * C n k (F.real (Set.Ioi z)) ∂(volume.restrict (Set.Ioc a b)))
      - (∫ s, id s * A n k (F.real (Set.Ici s)) ∂ℓ.KV)
      - ∫ s, (s - a) * AP n k (F.real (Set.Ici s)) ∂ℓ.KP := by
  haveI := hF.prob
  rw [lotLoss_eq hab hkn ℓ hF, intervalIntegral.integral_of_le hab]
  have i1 : Integrable (fun z => lam * A n k (F.real (Set.Ioi z))) (volume.restrict (Set.Ioc a b)) :=
    integrable_term (W := |lam|) measurable_const (Eventually.of_forall fun _ => le_rfl) continuous_A goodE_Ioi F
  have i2 := integrable_term ℓ.cdf_mono.measurable (bd_cdf ℓ (volume.restrict (Set.Ioc a b)))
    (continuous_C (n := n) (k := k)) goodE_Ioi F
  have := integral_sub i1 i2
  simp only [tail, wtail, id]
  rw [this]; ring

/-- Quadratic expansion of the loss. -/
theorem lotLoss_expand (hab : a ≤ b) (hkn : k ≤ n) (hF : IsLaw a b F) :
    ∃ K, 0 ≤ K ∧ ∀ t₀ ∈ Set.Icc a b, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      |lotLoss n k a b lam ℓ (mix ε F t₀) - lotLoss n k a b lam ℓ F - ε * lotVar n k a b lam ℓ F t₀| ≤
        K * ε ^ 2 := by
  obtain ⟨CA, hA0, hA⟩ := taylor_A (n := n) (k := k)
  obtain ⟨CC, hC0, hC⟩ := taylor_C (n := n) (k := k)
  obtain ⟨CP, hP0, hP⟩ := taylor_AP (n := n) (k := k)
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  refine ⟨|lam| * CA * (volume.restrict (Set.Ioc a b)).real univ +
    1 * CC * (volume.restrict (Set.Ioc a b)).real univ + max |a| |b| * CA * ℓ.KV.real univ +
    (b - a) * CP * ℓ.KP.real univ, by positivity, fun t₀ ht₀ ε hε => ?_⟩
  rw [lotLoss_terms ℓ hab hkn hF, lotLoss_terms ℓ hab hkn (isLaw_mix hF ht₀ hε.1 hε.2)]
  have e1 := vt_expand (μ := volume.restrict (Set.Ioc a b)) (w := fun _ => lam) (W := |lam|)
    measurable_const (Eventually.of_forall fun _ => le_rfl) continuous_A continuous_nD goodE_Ioi hA0 hA hF ht₀ hε.1 hε.2
  have e2 := vt_expand (μ := volume.restrict (Set.Ioc a b)) ℓ.cdf_mono.measurable (bd_cdf ℓ _)
    continuous_C continuous_dC goodE_Ioi hC0 hC hF ht₀ hε.1 hε.2
  have e3 := vt_expand measurable_id (bd_id ℓ) continuous_A continuous_nD goodE_Ici hA0 hA hF ht₀ hε.1 hε.2
  have e4 := vt_expand (measurable_id.sub_const a) (bd_sub ℓ) continuous_AP continuous_dAP goodE_Ici
    hP0 hP hF ht₀ hε.1 hε.2
  unfold lotVar
  simp only [id] at e1 e2 e3 e4 ⊢
  rw [abs_le] at e1 e2 e3 e4 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

theorem integrable_lotVar [IsProbabilityMeasure F] : Integrable (lotVar n k a b lam ℓ F) F :=
  (((integrable_vt_F (W := |lam|) measurable_const (Eventually.of_forall fun _ => le_rfl) continuous_nD
    goodE_Ioi F).sub (integrable_vt_F ℓ.cdf_mono.measurable (bd_cdf ℓ _) continuous_dC goodE_Ioi F)).sub
    (integrable_vt_F measurable_id (bd_id ℓ) continuous_nD goodE_Ici F)).sub
    (integrable_vt_F (measurable_id.sub_const a) (bd_sub ℓ) continuous_dAP goodE_Ici F)

theorem integral_lotVar [IsProbabilityMeasure F] : ∫ t, lotVar n k a b lam ℓ F t ∂F = 0 := by
  have i1 := integrable_vt_F (μ := volume.restrict (Set.Ioc a b)) (w := fun _ => lam) (W := |lam|)
    measurable_const (Eventually.of_forall fun _ => le_rfl) (continuous_nD (n := n) (k := k)) goodE_Ioi F
  have i2 := integrable_vt_F (μ := volume.restrict (Set.Ioc a b)) ℓ.cdf_mono.measurable (bd_cdf ℓ _)
    (continuous_dC (n := n) (k := k)) goodE_Ioi F
  have i3 := integrable_vt_F measurable_id (bd_id ℓ) (continuous_nD (n := n) (k := k)) goodE_Ici F
  have i4 := integrable_vt_F (measurable_id.sub_const a) (bd_sub ℓ) (continuous_dAP (n := n) (k := k)) goodE_Ici F
  have h1 := integral_sub ((i1.sub i2).sub i3) i4
  have h2 := integral_sub (i1.sub i2) i3
  have h3 := integral_sub i1 i2
  have z1 := integral_vt (μ := volume.restrict (Set.Ioc a b)) (w := fun _ => lam) (W := |lam|)
    measurable_const (Eventually.of_forall fun _ => le_rfl) (continuous_nD (n := n) (k := k)) goodE_Ioi F
  have z2 := integral_vt (μ := volume.restrict (Set.Ioc a b)) ℓ.cdf_mono.measurable (bd_cdf ℓ _)
    (continuous_dC (n := n) (k := k)) goodE_Ioi F
  have z3 := integral_vt measurable_id (bd_id ℓ) (continuous_nD (n := n) (k := k)) goodE_Ici F
  have z4 := integral_vt (measurable_id.sub_const a) (bd_sub ℓ) (continuous_dAP (n := n) (k := k)) goodE_Ici F
  simp only [Pi.sub_apply, id] at h1 h2 h3 z1 z2 z3 z4
  unfold lotVar
  try simp only [id]
  linarith

/-- **The first-order condition at a worst law.** -/
theorem lotVar_worst (hab : a ≤ b) (hkn : k ≤ n) (hF : IsLaw a b F)
    (hw : ∀ F' ∈ Laws a b, lotLoss n k a b lam ℓ F' ≤ lotLoss n k a b lam ℓ F) :
    (∀ t₀ ∈ Set.Icc a b, lotVar n k a b lam ℓ F t₀ ≤ 0) ∧ ∀ᵐ t₀ ∂F, lotVar n k a b lam ℓ F t₀ = 0 := by
  haveI := hF.prob
  obtain ⟨K, hK0, hK⟩ := lotLoss_expand (lam := lam) ℓ hab hkn hF
  have h1 : ∀ t₀ ∈ Set.Icc a b, lotVar n k a b lam ℓ F t₀ ≤ 0 := by
    intro t₀ ht₀
    by_contra hcon
    push Not at hcon
    set φ := lotVar n k a b lam ℓ F t₀
    set ε := min 1 (φ / (2 * (K + 1)))
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have h2 := (abs_le.1 (hK t₀ ht₀ ε ⟨hε0.le, hε1⟩)).1
    have h3 := hw _ (isLaw_mix hF ht₀ hε0.le hε1)
    have h4 : ε * (2 * (K + 1)) ≤ φ := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith [mul_pos hε0 hcon, mul_pos hε0 hε0]
  refine ⟨h1, ?_⟩
  have h2 := (integral_eq_zero_iff_of_nonneg_ae (f := fun t => -lotVar n k a b lam ℓ F t)
    (hF.ae_mem.mono fun t ht => by simpa using h1 t ht) (integrable_lotVar ℓ).neg).1
    (by rw [integral_neg, integral_lotVar, neg_zero])
  exact h2.mono fun t ht => by simpa using ht

/-- Increments of the variation. -/
theorem lotVar_sub [IsProbabilityMeasure F] {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    lotVar n k a b lam ℓ F t - lotVar n k a b lam ℓ F s =
      (∫ z in s..t, (lam * (n * D n k (tail F z)) - ℓ.cdf z * dC n k (tail F z)))
      - (∫ z in Set.Ioc s t, z * (n * D n k (wtail F z)) ∂ℓ.KV)
      - ∫ z in Set.Ioc s t, (z - a) * dAP n k (wtail F z) ∂ℓ.KP := by
  have keyI : ∀ (w φ : ℝ → ℝ) (W : ℝ), Measurable w →
      (∀ᵐ z ∂(volume.restrict (Set.Ioc a b)), |w z| ≤ W) → Continuous φ →
      vt (volume.restrict (Set.Ioc a b)) w φ Set.Ioi F t - vt (volume.restrict (Set.Ioc a b)) w φ Set.Ioi F s =
        ∫ z in s..t, w z * φ (tail F z) := by
    intro w φ W hw hW hφ
    unfold vt
    rw [← integral_sub (integrable_vt hw hW hφ goodE_Ioi F t) (integrable_vt hw hW hφ goodE_Ioi F s),
      intervalIntegral.integral_of_le hst, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume s, Measure.ae_ne volume t] with z hzs hzt
    by_cases h1 : z ∈ Set.Ioc s t
    · have h2 : z ∈ Set.Ioc a b := ⟨hs.trans_lt h1.1, h1.2.trans ht⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      have e1 : t ∈ Set.Ioi z := lt_of_le_of_ne h1.2 hzt
      have e2 : s ∉ Set.Ioi z := not_lt.2 h1.1.le
      rw [Set.indicator_of_mem e1, Set.indicator_of_notMem e2]; unfold tail; ring
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : z ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem h2]
        have e : (Set.Ioi z).indicator (fun _ => (1 : ℝ)) t = (Set.Ioi z).indicator (fun _ => (1 : ℝ)) s := by
          by_cases h3 : z < s
          · rw [Set.indicator_of_mem (show s ∈ Set.Ioi z from h3),
              Set.indicator_of_mem (show t ∈ Set.Ioi z from h3.trans_le hst)]
          · have h4 : ¬ z < t := fun h => h1 ⟨lt_of_le_of_ne (not_lt.1 h3) hzs.symm, h.le⟩
            rw [Set.indicator_of_notMem (show s ∉ Set.Ioi z from h3),
              Set.indicator_of_notMem (show t ∉ Set.Ioi z from h4)]
        rw [e]; ring
      · rw [Set.indicator_of_notMem h2]
  have keyC : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (w φ : ℝ → ℝ) (W : ℝ), Measurable w →
      (∀ᵐ z ∂μ, |w z| ≤ W) → Continuous φ →
      vt μ w φ Set.Ici F t - vt μ w φ Set.Ici F s = ∫ z in Set.Ioc s t, w z * φ (wtail F z) ∂μ := by
    intro μ _ w φ W hw hW hφ
    unfold vt
    rw [← integral_sub (integrable_vt hw hW hφ goodE_Ici F t) (integrable_vt hw hW hφ goodE_Ici F s),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    by_cases h1 : z ∈ Set.Ioc s t
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show t ∈ Set.Ici z from h1.2),
        Set.indicator_of_notMem (show s ∉ Set.Ici z from not_le.2 h1.1)]; unfold wtail; ring
    · rw [Set.indicator_of_notMem h1]
      have e : (Set.Ici z).indicator (fun _ => (1 : ℝ)) t = (Set.Ici z).indicator (fun _ => (1 : ℝ)) s := by
        by_cases h3 : z ≤ s
        · rw [Set.indicator_of_mem (show s ∈ Set.Ici z from h3),
            Set.indicator_of_mem (show t ∈ Set.Ici z from h3.trans hst)]
        · have h4 : ¬ z ≤ t := fun h => h1 ⟨not_le.1 h3, h⟩
          rw [Set.indicator_of_notMem (show s ∉ Set.Ici z from h3),
            Set.indicator_of_notMem (show t ∉ Set.Ici z from h4)]
      rw [e]; ring
  have e1 := keyI (fun _ => lam) (fun q => n * D n k q) |lam| measurable_const
    (Eventually.of_forall fun _ => le_rfl) continuous_nD
  have e2 := keyI ℓ.cdf (dC n k) 1 ℓ.cdf_mono.measurable (bd_cdf ℓ _) continuous_dC
  have e3 := keyC ℓ.KV id (fun q => n * D n k q) _ measurable_id (bd_id ℓ) continuous_nD
  have e4 := keyC ℓ.KP (fun s => s - a) (dAP n k) _ (measurable_id.sub_const a) (bd_sub ℓ) continuous_dAP
  have i1 : IntervalIntegrable (fun z => lam * (n * D n k (tail F z))) volume s t :=
    (intervalIntegrable_comp_tail F (continuous_nD (n := n) (k := k)) s t).const_mul lam
  have i2 : IntervalIntegrable (fun z => ℓ.cdf z * dC n k (tail F z)) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact integrable_term ℓ.cdf_mono.measurable (bd_cdf ℓ _) (continuous_dC (n := n) (k := k)) goodE_Ioi F
  rw [intervalIntegral.integral_sub i1 i2]
  unfold lotVar
  simp only [id] at e3 e4 ⊢
  linarith

end lv

end RMUA
