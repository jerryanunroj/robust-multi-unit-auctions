import RobustMultiUnitAuctions.FullSupply2

/-!
# Normalization (Section 2)

Dividing bids and payments by a positive constant changes neither the classes nor the ratio, and it
multiplies losses and values by the constant.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b a' b' c lam : ℝ}

/-! ### Extended reals -/

theorem EReal.pos_mul_sub (hc : 0 < c) (x y : EReal) (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    (c : EReal) * (x - y) = (c : EReal) * x - (c : EReal) * y := by
  have hc' : (0 : EReal) < (c : EReal) := EReal.coe_pos.2 hc
  induction x with
  | bot => exact absurd rfl hx
  | top =>
    induction y with
    | bot => exact absurd rfl hy
    | top => simp [sub_eq_add_neg, EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc]
    | coe y => rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul, EReal.top_sub_coe]
  | coe x =>
    induction y with
    | bot => exact absurd rfl hy
    | top => simp [sub_eq_add_neg, EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc]
    | coe y => norm_cast; ring

theorem EReal.inv_mul_cancel_coe (hc : 0 < c) (x : EReal) : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]

theorem EReal.mul_inv_cancel_coe (hc : 0 < c) (x : EReal) : (c : EReal) * (((c⁻¹ : ℝ) : EReal) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]

theorem eexp_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hc : 0 < c) :
    eexp μ (fun z => c * f z) = (c : EReal) * eexp μ f := by
  unfold eexp
  have e : ∀ g : α → ℝ, ∫⁻ z, ENNReal.ofReal (c * g z) ∂μ = ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
    intro g
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z => ENNReal.ofReal_mul hc.le
  have e2 : ∀ z, -(c * f z) = c * -f z := fun z => by ring
  simp_rw [e2]
  rw [e, e (fun z => -f z), EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc.le,
    EReal.pos_mul_sub hc _ _ (EReal.coe_ennreal_ne_bot _) (EReal.coe_ennreal_ne_bot _)]

theorem eexp_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {g : α → β}
    (hg : Measurable g) {f : β → ℝ} (hf : Measurable f) : eexp (μ.map g) f = eexp μ (f ∘ g) := by
  unfold eexp
  rw [lintegral_map hf.ennreal_ofReal hg, lintegral_map hf.neg.ennreal_ofReal hg]; rfl

/-! ### Scaling a mechanism -/

/-- Multiply bids and payments by `c`. -/
noncomputable def Mechanism.scale (M : Mechanism n k a b) (c : ℝ) (hc : 0 < c) (ha : a' = c * a) (hb : b' = c * b) :
    Mechanism n k a' b' where
  x v i := M.x (fun j => c⁻¹ * v j) i
  p v i := c * M.p (fun j => c⁻¹ * v j) i
  meas_x i := (M.meas_x i).comp (by fun_prop)
  meas_p i := ((M.meas_p i).comp
    (by fun_prop : Measurable fun (v : Fin n → ℝ) (j : Fin n) => c⁻¹ * v j)).const_mul c
  x_nonneg v hv := M.x_nonneg _ (by
    intro i; have := hv i; rw [ha, hb] at this
    exact ⟨(le_inv_mul_iff₀ hc).2 this.1, (inv_mul_le_iff₀ hc).2 this.2⟩)
  x_le_one v hv := M.x_le_one _ (by
    intro i; have := hv i; rw [ha, hb] at this
    exact ⟨(le_inv_mul_iff₀ hc).2 this.1, (inv_mul_le_iff₀ hc).2 this.2⟩)
  feasible v hv := M.feasible _ (by
    intro i; have := hv i; rw [ha, hb] at this
    exact ⟨(le_inv_mul_iff₀ hc).2 this.1, (inv_mul_le_iff₀ hc).2 this.2⟩)
  ic v hv i z hz := by
    have h0 : ∀ y, y ∈ Set.Icc a' b' → c⁻¹ * y ∈ Set.Icc a b := fun y hy => by
      rw [ha, hb] at hy
      exact ⟨(le_inv_mul_iff₀ hc).2 hy.1, (inv_mul_le_iff₀ hc).2 hy.2⟩
    have h := M.ic (fun j => c⁻¹ * v j) (fun j => h0 _ (hv j)) i (c⁻¹ * z) (h0 _ hz)
    have e : (fun j => c⁻¹ * Function.update v i z j) = Function.update (fun j => c⁻¹ * v j) i (c⁻¹ * z) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left h hc.le
    have h3 : c * (c⁻¹ * v i) = v i := mul_inv_cancel_left₀ hc.ne' _
    simp only [mul_sub, ← mul_assoc] at h2 ⊢
    rw [mul_assoc c, h3] at h2
    exact h2
  ir v hv i := by
    have h0 : ∀ y, y ∈ Set.Icc a' b' → c⁻¹ * y ∈ Set.Icc a b := fun y hy => by
      rw [ha, hb] at hy
      exact ⟨(le_inv_mul_iff₀ hc).2 hy.1, (inv_mul_le_iff₀ hc).2 hy.2⟩
    have h := mul_nonneg hc.le (M.ir (fun j => c⁻¹ * v j) (fun j => h0 _ (hv j)) i)
    have h3 : c * (c⁻¹ * v i) = v i := mul_inv_cancel_left₀ hc.ne' _
    rw [mul_sub, ← mul_assoc, h3] at h
    exact h

theorem Mechanism.ext' {M M' : Mechanism n k a b} (hx : M.x = M'.x) (hp : M.p = M'.p) : M = M' := by
  cases M; cases M'; cases hx; cases hp; rfl

section scale
variable (hc : 0 < c) (ha : a' = c * a) (hb : b' = c * b)
include hc ha hb

theorem ha_inv : a = c⁻¹ * a' := by rw [ha, inv_mul_cancel_left₀ hc.ne']
theorem hb_inv : b = c⁻¹ * b' := by rw [hb, inv_mul_cancel_left₀ hc.ne']

theorem scale_inv (M : Mechanism n k a b) :
    (M.scale c hc ha hb).scale c⁻¹ (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb) = M := by
  refine Mechanism.ext' ?_ ?_ <;> funext v i <;> simp only [Mechanism.scale, inv_inv]
  · have e : (fun j => c⁻¹ * (c * v j)) = v := funext fun j => inv_mul_cancel_left₀ hc.ne' _
    rw [e]
  · have e : (fun j => c⁻¹ * (c * v j)) = v := funext fun j => inv_mul_cancel_left₀ hc.ne' _
    rw [e, inv_mul_cancel_left₀ hc.ne']

theorem scale_inv' (M : Mechanism n k a' b') :
    (M.scale c⁻¹ (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb)).scale c hc ha hb = M := by
  refine Mechanism.ext' ?_ ?_ <;> funext v i <;> simp only [Mechanism.scale, inv_inv]
  · have e : (fun j => c * (c⁻¹ * v j)) = v := funext fun j => mul_inv_cancel_left₀ hc.ne' _
    rw [e]
  · have e : (fun j => c * (c⁻¹ * v j)) = v := funext fun j => mul_inv_cancel_left₀ hc.ne' _
    rw [e, mul_inv_cancel_left₀ hc.ne']

theorem isLaw_scale {F : Measure ℝ} (hF : IsLaw a b F) : IsLaw a' b' (F.map fun t => c * t) := by
  haveI := hF.prob
  have hm : Measurable fun t : ℝ => c * t := by fun_prop
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_⟩
  rw [Measure.map_apply hm measurableSet_Icc.compl]
  refine measure_mono_null (fun t ht => fun h => ht ?_) hF.supp
  simp only [Set.mem_Icc]; rw [ha, hb]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc.le, mul_le_mul_of_nonneg_left h.2 hc.le⟩

omit ha hb in
theorem iid_scale (F : Measure ℝ) [IsProbabilityMeasure F] :
    iid n (F.map fun t => c * t) = (iid n F).map fun v j => c * v j := by
  have hm : Measurable fun t : ℝ => c * t := by fun_prop
  haveI : IsProbabilityMeasure (F.map fun t => c * t) := Measure.isProbabilityMeasure_map hm.aemeasurable
  unfold iid
  rw [Measure.pi_map_pi fun _ => hm.aemeasurable]

omit ha hb in
theorem Rev_scale (M : Mechanism n k a b) (ha : a' = c * a) (hb : b' = c * b) {F : Measure ℝ}
    [IsProbabilityMeasure F] : Rev (M.scale c hc ha hb) (F.map fun t => c * t) = (c : EReal) * Rev M F := by
  unfold Rev
  rw [iid_scale hc F, eexp_map (by fun_prop) (Finset.measurable_sum _ fun i _ => (M.scale c hc ha hb).meas_p i),
    ← eexp_const_mul hc]
  congr 1; funext v
  simp only [Function.comp, Mechanism.scale, Finset.mul_sum]
  have e : (fun j => c⁻¹ * (c * v j)) = v := funext fun j => inv_mul_cancel_left₀ hc.ne' _
  rw [e]

omit ha hb in
theorem Bench_scale {F : Measure ℝ} (hF : IsLaw a b F) (hab : a ≤ b) (hkn : k ≤ n) :
    Bench n k (F.map fun t => c * t) = c * Bench n k F := by
  have hF' := isLaw_scale (a' := c * a) (b' := c * b) hc rfl rfl hF
  haveI := hF.prob
  have hm : Measurable fun t : ℝ => c * t := by fun_prop
  rw [Bench_eq hF' (mul_le_mul_of_nonneg_left hab hc.le) hkn, Bench_eq hF hab hkn]
  have e : ∀ t, tail (F.map fun t => c * t) (c * t) = tail F t := fun t => by
    unfold tail
    rw [map_measureReal_apply hm measurableSet_Ioi]
    congr 1; ext s; exact mul_lt_mul_iff_right₀ hc
  have h := intervalIntegral.integral_comp_mul_left (a := a) (b := b)
    (fun t => A n k (tail (F.map fun t => c * t) t)) hc.ne'
  simp_rw [e] at h
  rw [h, smul_eq_mul]; field_simp

/-- Loss scales by `c`. -/
theorem loss_scale (hab : a ≤ b) (hkn : k ≤ n) (M : Mechanism n k a b) {F : Measure ℝ} (hF : IsLaw a b F) :
    loss lam (M.scale c hc ha hb) (F.map fun t => c * t) = (c : EReal) * loss lam M F := by
  haveI := hF.prob
  unfold loss
  rw [Rev_scale hc M ha hb, Bench_scale hc hF hab hkn]
  have hR : Rev M F ≠ ⊤ ∨ Rev M F = ⊤ := (em _).symm
  have e : ((lam * (c * Bench n k F) : ℝ) : EReal) = (c : EReal) * ((lam * Bench n k F : ℝ) : EReal) := by
    rw [← EReal.coe_mul]; congr 1; ring
  rw [e]
  generalize lam * Bench n k F = u
  induction Rev M F with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul, EReal.coe_sub_bot, EReal.coe_sub_bot,
      EReal.coe_mul_top_of_pos hc]
  | top => simp [sub_eq_add_neg, EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc]
  | coe x => norm_cast; ring

theorem worstLoss_scale_le (hab : a ≤ b) (hkn : k ≤ n) (M : Mechanism n k a b) :
    (c : EReal) * worstLoss lam M ≤ worstLoss lam (M.scale c hc ha hb) := by
  have h : worstLoss lam M ≤ ((c⁻¹ : ℝ) : EReal) * worstLoss lam (M.scale c hc ha hb) := by
    refine iSup₂_le fun F hF => ?_
    have h1 : loss lam (M.scale c hc ha hb) (F.map fun t => c * t) ≤ worstLoss lam (M.scale c hc ha hb) :=
      le_iSup₂ (f := fun F (_ : F ∈ Laws a' b') => loss lam (M.scale c hc ha hb) F) _ (isLaw_scale hc ha hb hF)
    rw [loss_scale hc ha hb hab hkn M hF] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
    rwa [EReal.inv_mul_cancel_coe hc] at h2
  have h2 := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc.le)
  rwa [EReal.mul_inv_cancel_coe hc] at h2

/-- Worst-case loss scales by `c`. -/
theorem worstLoss_scale (hab : a ≤ b) (hkn : k ≤ n) (M : Mechanism n k a b) :
    worstLoss lam (M.scale c hc ha hb) = (c : EReal) * worstLoss lam M := by
  refine le_antisymm ?_ (worstLoss_scale_le hc ha hb hab hkn M)
  have hab' : a' ≤ b' := by rw [ha, hb]; exact mul_le_mul_of_nonneg_left hab hc.le
  have h := worstLoss_scale_le (lam := lam) (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb) hab' hkn
    (M.scale c hc ha hb)
  rw [scale_inv hc ha hb M] at h
  have h2 := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc.le)
  rwa [EReal.mul_inv_cancel_coe hc] at h2

/-- The classes correspond under scaling. -/
def ClassScale (𝓒 : Set (Mechanism n k a b)) (𝓒' : Set (Mechanism n k a' b')) : Prop :=
  (∀ M ∈ 𝓒, M.scale c hc ha hb ∈ 𝓒') ∧
    ∀ M ∈ 𝓒', M.scale c⁻¹ (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb) ∈ 𝓒

variable {𝓒 : Set (Mechanism n k a b)} {𝓒' : Set (Mechanism n k a' b')}

/-- **Regret values are multiplied by the scale.** -/
theorem value_scale (hab : a ≤ b) (hkn : k ≤ n) (h : ClassScale hc ha hb 𝓒 𝓒') :
    value lam 𝓒' = (c : EReal) * value lam 𝓒 := by
  refine le_antisymm ?_ (le_iInf₂ fun M hM => ?_)
  · have h1 : ((c⁻¹ : ℝ) : EReal) * value lam 𝓒' ≤ value lam 𝓒 := le_iInf₂ fun M hM => by
      have h2 : value lam 𝓒' ≤ worstLoss lam (M.scale c hc ha hb) := iInf₂_le _ (h.1 M hM)
      rw [worstLoss_scale hc ha hb hab hkn] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
      rwa [EReal.inv_mul_cancel_coe hc] at h3
    have h3 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 hc.le)
    rwa [EReal.mul_inv_cancel_coe hc] at h3
  · have h2 : value lam 𝓒 ≤ worstLoss lam _ := iInf₂_le _ (h.2 M hM)
    have h3 := mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.2 hc.le)
    rwa [← worstLoss_scale hc ha hb hab hkn, scale_inv' hc ha hb] at h3

/-- Optimal mechanisms correspond under scaling. -/
theorem isOptimal_scale (hab : a ≤ b) (hkn : k ≤ n) (h : ClassScale hc ha hb 𝓒 𝓒') (M : Mechanism n k a b) :
    IsOptimal lam 𝓒' (M.scale c hc ha hb) ↔ IsOptimal lam 𝓒 M := by
  unfold IsOptimal
  rw [worstLoss_scale hc ha hb hab hkn, value_scale hc ha hb hab hkn h]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨scale_inv hc ha hb M ▸ h.2 _ h1, ?_⟩
    rw [← EReal.inv_mul_cancel_coe hc (worstLoss lam M), h2, EReal.inv_mul_cancel_coe hc]
  · rintro ⟨h1, h2⟩; exact ⟨h.1 _ h1, by rw [h2]⟩

theorem worstRatio_scale_le (hab : a ≤ b) (hkn : k ≤ n) (M : Mechanism n k a b) :
    worstRatio (M.scale c hc ha hb) ≤ worstRatio M := by
  refine le_iInf₂ fun F hF => ?_
  haveI := hF.1.prob
  have h1 := Bench_scale (k := k) (n := n) hc hF.1 hab hkn
  refine (iInf₂_le (f := fun F _ => Rev (M.scale c hc ha hb) F / ((Bench n k F : ℝ) : EReal)) (F.map fun t => c * t)
    ⟨isLaw_scale hc ha hb hF.1, by rw [h1]; exact mul_pos hc hF.2⟩).trans ?_
  beta_reduce
  rw [Rev_scale hc M ha hb, h1, EReal.div_eq_inv_mul, EReal.div_eq_inv_mul, ← EReal.coe_inv, ← EReal.coe_inv,
    mul_inv, mul_comm c⁻¹, EReal.coe_mul, mul_assoc, EReal.inv_mul_cancel_coe hc]

theorem worstRatio_scale (hab : a ≤ b) (hkn : k ≤ n) (M : Mechanism n k a b) :
    worstRatio (M.scale c hc ha hb) = worstRatio M := by
  refine le_antisymm (worstRatio_scale_le hc ha hb hab hkn M) ?_
  have hab' : a' ≤ b' := by rw [ha, hb]; exact mul_le_mul_of_nonneg_left hab hc.le
  have h := worstRatio_scale_le (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb) hab' hkn (M.scale c hc ha hb)
  rwa [scale_inv hc ha hb M] at h

/-- **Ratios are unchanged.** -/
theorem ratio_scale (hab : a ≤ b) (hkn : k ≤ n) (h : ClassScale hc ha hb 𝓒 𝓒') : ratio 𝓒' = ratio 𝓒 := by
  refine le_antisymm (iSup₂_le fun M hM => ?_) (iSup₂_le fun M hM => ?_)
  · rw [← scale_inv' hc ha hb M, worstRatio_scale hc ha hb hab hkn]
    exact le_iSup₂ (f := fun M _ => worstRatio M) _ (h.2 M hM)
  · rw [← worstRatio_scale hc ha hb hab hkn]
    exact le_iSup₂ (f := fun M _ => worstRatio M) _ (h.1 M hM)

/-! ### The classes -/

theorem classScale_univ : ClassScale hc ha hb (univ : Set (Mechanism n k a b)) univ :=
  ⟨fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩

theorem box_inv {v : Fin n → ℝ} (hv : v ∈ box n a' b') : (fun j => c⁻¹ * v j) ∈ box n a b := by
  intro i; have := hv i; rw [ha, hb] at this
  exact ⟨(le_inv_mul_iff₀ hc).2 this.1, (inv_mul_le_iff₀ hc).2 this.2⟩

theorem scale_mandatory {M : Mechanism n k a b} (hM : M ∈ mandatory n k a b) :
    M.scale c hc ha hb ∈ mandatory n k a' b' := by
  intro v hv
  exact hM (fun j => c⁻¹ * v j) (box_inv hc ha hb hv)

theorem classScale_mandatory : ClassScale hc ha hb (mandatory n k a b) (mandatory n k a' b') :=
  ⟨fun _ h => scale_mandatory hc ha hb h,
    fun _ h => scale_mandatory (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb) h⟩

theorem scale_standard (hk : 1 ≤ k) (hkn : k ≤ n) {M : Mechanism n k a b} (hM : M ∈ standard n k a b) :
    M.scale c hc ha hb ∈ standard n k a' b' := by
  intro v hv i hi
  change M.x (fun j => c⁻¹ * v j) i = 0
  refine hM _ (box_inv hc ha hb hv) i ?_
  rw [lt_ordStat_iff _ hk hkn] at hi ⊢
  convert hi using 1
  unfold cnt; congr 1; ext j
  simp only [Finset.mem_filter, Set.mem_Ioi]
  rw [mul_lt_mul_iff_right₀ (inv_pos.2 hc)]

theorem classScale_standard (hk : 1 ≤ k) (hkn : k ≤ n) :
    ClassScale hc ha hb (standard n k a b) (standard n k a' b') :=
  ⟨fun _ h => scale_standard hc ha hb hk hkn h,
    fun _ h => scale_standard (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb) hk hkn h⟩

/-- Multiply the thresholds of a lottery by `c`. -/
noncomputable def Lottery.scale (ℓ : Lottery a b) : Lottery a' b' where
  KV := ℓ.KV.map fun t => c * t
  KP := ℓ.KP.map fun t => c * t
  prob := by
    have hm : Measurable fun t : ℝ => c * t := by fun_prop
    rw [← Measure.map_add _ _ hm]
    exact Measure.isProbabilityMeasure_map hm.aemeasurable
  supp := by
    have hm : Measurable fun t : ℝ => c * t := by fun_prop
    rw [← Measure.map_add _ _ hm]
    exact (isLaw_scale hc ha hb ⟨ℓ.prob, ℓ.supp⟩).supp

theorem lotteryWins_scale (f : Bool) (s : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    lotteryWins k ((f, c * s), π) v i ↔ lotteryWins k ((f, s), π) (fun j => c⁻¹ * v j) i := by
  classical
  have h1 : ∀ j, s ≤ c⁻¹ * v j ↔ c * s ≤ v j := fun j => le_inv_mul_iff₀ hc
  have h2 : ∀ j, c⁻¹ * v j < s ↔ v j < c * s := fun j => inv_mul_lt_iff₀ hc
  have h3 : ∀ i j, c⁻¹ * v i < c⁻¹ * v j ↔ v i < v j := fun i j => mul_lt_mul_iff_right₀ (inv_pos.2 hc)
  have h4 : ∀ i j, c⁻¹ * v i = c⁻¹ * v j ↔ v i = v j := fun i j => mul_right_inj' (inv_pos.2 hc).ne'
  unfold lotteryWins poolWins vickWins beats
  simp only [h1, h2, h3, h4]
  congr!

open scoped Pointwise in
theorem critPay_scale (f : Bool) (s : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    critPay a' b' (lotteryWins k ((f, c * s), π)) v i =
      c * critPay a b (lotteryWins k ((f, s), π)) (fun j => c⁻¹ * v j) i := by
  unfold critPay
  have hw := lotteryWins_scale (k := k) hc ha hb f s π
  by_cases h : lotteryWins k ((f, s), π) (fun j => c⁻¹ * v j) i
  · rw [if_pos h, if_pos ((hw v i).2 h), ← smul_eq_mul (a := c) (b := sInf _), ← Real.sInf_smul_of_nonneg hc.le]
    congr 1; ext t
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    have e : ∀ t, (fun j => c⁻¹ * Function.update v i t j) = Function.update (fun j => c⁻¹ * v j) i (c⁻¹ * t) := by
      intro t; ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨c⁻¹ * t, ⟨?_, by rw [← e]; exact (hw _ i).1 h2⟩, mul_inv_cancel_left₀ hc.ne' _⟩
      rw [ha, hb] at h1
      exact ⟨(le_inv_mul_iff₀ hc).2 h1.1, (inv_mul_le_iff₀ hc).2 h1.2⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, (hw _ i).2 (by rw [e, inv_mul_cancel_left₀ hc.ne']; exact h2)⟩
      rw [ha, hb]
      exact ⟨mul_le_mul_of_nonneg_left h1.1 hc.le, mul_le_mul_of_nonneg_left h1.2 hc.le⟩
  · rw [if_neg h, if_neg fun h2 => h ((hw v i).1 h2), mul_zero]

theorem coinLaw_scale (ℓ : Lottery a b) : (ℓ.scale hc ha hb).coinLaw = ℓ.coinLaw.map fun z => (z.1, c * z.2) := by
  have hm : Measurable fun t : ℝ => c * t := by fun_prop
  have hg : Measurable fun z : Bool × ℝ => (z.1, c * z.2) := by fun_prop
  have hf : ∀ f : Bool, Measurable fun s : ℝ => (f, s) := fun f => measurable_const.prodMk measurable_id
  unfold Lottery.coinLaw Lottery.scale
  rw [Measure.map_add _ _ hg]
  simp only
  rw [Measure.map_map (hf _) hm, Measure.map_map (hf _) hm, Measure.map_map hg (hf _), Measure.map_map hg (hf _)]
  rfl

/-- The scaled auction is the auction with scaled thresholds. -/
theorem scale_lotteryAuction (h0 : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (h0' : 0 ≤ a') (hab' : a' ≤ b')
    (ℓ : Lottery a b) : (lotteryAuction h0 hab hkn ℓ).toMechanism.scale c hc ha hb =
      (lotteryAuction h0' hab' hkn (ℓ.scale hc ha hb)).toMechanism := by
  have hg : Measurable fun z : Bool × ℝ => (z.1, c * z.2) := by fun_prop
  have hG : Measurable fun ω : (Bool × ℝ) × Equiv.Perm (Fin n) => ((ω.1.1, c * ω.1.2), ω.2) := by fun_prop
  have hμ : (ℓ.scale hc ha hb).coinLaw.prod (permLaw n) =
      (ℓ.coinLaw.prod (permLaw n)).map fun ω => ((ω.1.1, c * ω.1.2), ω.2) := by
    rw [coinLaw_scale]
    have := Measure.map_prod_map ℓ.coinLaw (permLaw n) hg measurable_id
    rw [Measure.map_id] at this
    rw [this]; rfl
  refine Mechanism.ext' ?_ ?_ <;> funext v i
  · change (ℓ.coinLaw.prod (permLaw n)).real {ω | lotteryWins k ω (fun j => c⁻¹ * v j) i} =
      ((ℓ.scale hc ha hb).coinLaw.prod (permLaw n)).real {ω | lotteryWins k ω v i}
    have hS : MeasurableSet {ω : (Bool × ℝ) × Equiv.Perm (Fin n) | lotteryWins k ω v i} :=
      (measurable_id.prodMk measurable_const : Measurable fun ω => (ω, v)) (measurableSet_lotteryWins i)
    rw [hμ, map_measureReal_apply hG hS]
    congr 1; ext ω
    exact (lotteryWins_scale (k := k) hc ha hb ω.1.1 ω.1.2 ω.2 v i).symm
  · change c * ∫ ω, critPay a b (lotteryWins k ω) (fun j => c⁻¹ * v j) i ∂(ℓ.coinLaw.prod (permLaw n)) =
      ∫ ω, critPay a' b' (lotteryWins k ω) v i ∂((ℓ.scale hc ha hb).coinLaw.prod (permLaw n))
    have hP : Measurable fun ω : (Bool × ℝ) × Equiv.Perm (Fin n) => critPay a' b' (lotteryWins k ω) v i :=
      (measurable_critPay hab' measurableSet_lotteryWins monoRule_lottery i).comp
        (measurable_id.prodMk measurable_const)
    rw [hμ, integral_map hG.aemeasurable hP.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact (critPay_scale (k := k) hc ha hb ω.1.1 ω.1.2 ω.2 v i).symm

theorem scale_rand {M : Mechanism n k a b} (hM : M ∈ randReserve n k a b) :
    M.scale c hc ha hb ∈ randReserve n k a' b' := by
  obtain ⟨h0, hab, hkn, ℓ, h1, rfl⟩ := hM
  have h0' : 0 ≤ a' := by rw [ha]; exact mul_nonneg hc.le h0
  have hab' : a' ≤ b' := by rw [ha, hb]; exact mul_le_mul_of_nonneg_left hab hc.le
  exact ⟨h0', hab', hkn, ℓ.scale hc ha hb, by simp [Lottery.scale, h1],
    scale_lotteryAuction hc ha hb h0 hab hkn h0' hab' ℓ⟩

theorem scale_det {M : Mechanism n k a b} (hM : M ∈ detReserve n k a b) :
    M.scale c hc ha hb ∈ detReserve n k a' b' := by
  obtain ⟨h0, hab, hkn, ℓ, h1, ⟨s, hs, h2⟩, rfl⟩ := hM
  have h0' : 0 ≤ a' := by rw [ha]; exact mul_nonneg hc.le h0
  have hab' : a' ≤ b' := by rw [ha, hb]; exact mul_le_mul_of_nonneg_left hab hc.le
  refine ⟨h0', hab', hkn, ℓ.scale hc ha hb, by simp [Lottery.scale, h1], ⟨c * s, ?_, ?_⟩,
    scale_lotteryAuction hc ha hb h0 hab hkn h0' hab' ℓ⟩
  · rw [ha, hb]; exact ⟨mul_le_mul_of_nonneg_left hs.1 hc.le, mul_le_mul_of_nonneg_left hs.2 hc.le⟩
  · simp only [Lottery.scale, h2]; exact Measure.map_dirac' (by fun_prop) _

theorem scale_noReserve {M : Mechanism n k a b} (hM : M ∈ noReserve n k a b) :
    M.scale c hc ha hb ∈ noReserve n k a' b' := by
  obtain ⟨h0, hab, hkn, ℓ, h1, h2, rfl⟩ := hM
  have h0' : 0 ≤ a' := by rw [ha]; exact mul_nonneg hc.le h0
  have hab' : a' ≤ b' := by rw [ha, hb]; exact mul_le_mul_of_nonneg_left hab hc.le
  refine ⟨h0', hab', hkn, ℓ.scale hc ha hb, by simp [Lottery.scale, h1], ?_,
    scale_lotteryAuction hc ha hb h0 hab hkn h0' hab' ℓ⟩
  simp only [Lottery.scale, h2, ha]; exact Measure.map_dirac' (by fun_prop) _

theorem classScale_rand : ClassScale hc ha hb (randReserve n k a b) (randReserve n k a' b') :=
  ⟨fun _ h => scale_rand hc ha hb h, fun _ h => scale_rand (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb) h⟩
theorem classScale_det : ClassScale hc ha hb (detReserve n k a b) (detReserve n k a' b') :=
  ⟨fun _ h => scale_det hc ha hb h, fun _ h => scale_det (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb) h⟩
theorem classScale_noReserve : ClassScale hc ha hb (noReserve n k a b) (noReserve n k a' b') :=
  ⟨fun _ h => scale_noReserve hc ha hb h,
    fun _ h => scale_noReserve (inv_pos.2 hc) (ha_inv hc ha hb) (hb_inv hc ha hb) h⟩

end scale

/-- **Normalization.** Passing from `[a/b,1]` to `[a,b]`, with `b>0`, multiplies regret values by `b` and leaves ratios unchanged,
in every class. -/
theorem normalization (hb : 0 < b) (hab : a ≤ b) (hk : 1 ≤ k) (hkn : k ≤ n) (lam : ℝ) :
    let N := fun (𝓒 : Set (Mechanism n k (a / b) 1)) (𝓒' : Set (Mechanism n k a b)) =>
      value lam 𝓒' = (b : EReal) * value lam 𝓒 ∧ ratio 𝓒' = ratio 𝓒
    N univ univ ∧ N (standard n k _ _) (standard n k _ _) ∧ N (mandatory n k _ _) (mandatory n k _ _) ∧
      N (randReserve n k _ _) (randReserve n k _ _) ∧ N (detReserve n k _ _) (detReserve n k _ _) ∧
      N (noReserve n k _ _) (noReserve n k _ _) := by
  have h1 : a = b * (a / b) := by field_simp
  have h2 : b = b * 1 := (mul_one b).symm
  have h3 : a / b ≤ 1 := (div_le_one hb).2 hab
  intro N
  exact ⟨⟨value_scale hb h1 h2 h3 hkn (classScale_univ hb h1 h2), ratio_scale hb h1 h2 h3 hkn (classScale_univ hb h1 h2)⟩,
    ⟨value_scale hb h1 h2 h3 hkn (classScale_standard hb h1 h2 hk hkn), ratio_scale hb h1 h2 h3 hkn (classScale_standard hb h1 h2 hk hkn)⟩,
    ⟨value_scale hb h1 h2 h3 hkn (classScale_mandatory hb h1 h2), ratio_scale hb h1 h2 h3 hkn (classScale_mandatory hb h1 h2)⟩,
    ⟨value_scale hb h1 h2 h3 hkn (classScale_rand hb h1 h2), ratio_scale hb h1 h2 h3 hkn (classScale_rand hb h1 h2)⟩,
    ⟨value_scale hb h1 h2 h3 hkn (classScale_det hb h1 h2), ratio_scale hb h1 h2 h3 hkn (classScale_det hb h1 h2)⟩,
    ⟨value_scale hb h1 h2 h3 hkn (classScale_noReserve hb h1 h2), ratio_scale hb h1 h2 h3 hkn (classScale_noReserve hb h1 h2)⟩⟩

end RMUA
