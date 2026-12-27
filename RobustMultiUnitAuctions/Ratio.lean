import RobustMultiUnitAuctions.Theorem5
import RobustMultiUnitAuctions.Statics

/-!
# The maximin ratio as the zero of the minimax value (Section 7)
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a b lam lam₁ lam₂ α : ℝ}

theorem Bench_mem {F : Measure ℝ} (hF : IsLaw a b F) (hkn : k ≤ n) :
    Bench n k F ∈ Set.Icc (k * a) (k * b) := by
  haveI := hF.prob
  have hi := integrable_topSum (n := n) hF hkn
  have h := hF.ae_box.mono fun v hv => topSum_mem_Icc (n := n) (k := k) hv hkn
  constructor
  · have := integral_mono_ae (integrable_const (k * a : ℝ)) hi (h.mono fun v hv => hv.1)
    simpa [Bench] using this
  · have := integral_mono_ae hi (integrable_const (k * b : ℝ)) (h.mono fun v hv => hv.2)
    simpa [Bench] using this

/-- Changing the weight changes the loss by a multiple of first best. -/
theorem loss_weight (M : Mechanism n k a b) (F : Measure ℝ) (lam₁ lam₂ : ℝ) :
    loss lam₂ M F = loss lam₁ M F + (((lam₂ - lam₁) * Bench n k F : ℝ) : EReal) := by
  unfold loss
  rw [show lam₂ * Bench n k F = lam₁ * Bench n k F + (lam₂ - lam₁) * Bench n k F by ring, EReal.coe_add]
  generalize lam₁ * Bench n k F = u
  generalize (lam₂ - lam₁) * Bench n k F = w
  induction Rev M F with
  | bot => rw [EReal.coe_sub_bot, EReal.top_add_coe, ← EReal.coe_add, EReal.coe_sub_bot]
  | top => simp [EReal.sub_top]
  | coe x => norm_cast; ring

section secant
variable (hkn : k ≤ n) (h : lam₁ ≤ lam₂) (𝓒 : Set (Mechanism n k a b))
include hkn h

/-- Right inequality of (E-1). -/
theorem secant_upper : value lam₂ 𝓒 ≤ value lam₁ 𝓒 + ((k * b * (lam₂ - lam₁) : ℝ) : EReal) := by
  have h1 : ∀ M ∈ 𝓒, value lam₂ 𝓒 - ((k * b * (lam₂ - lam₁) : ℝ) : EReal) ≤ worstLoss lam₁ M := by
    intro M hM
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    refine (iInf₂_le M hM).trans (iSup₂_le fun F hF => ?_)
    rw [loss_weight M F lam₁ lam₂]
    refine add_le_add (le_iSup₂ (f := fun F _ => loss lam₁ M F) F hF) (EReal.coe_le_coe_iff.2 ?_)
    nlinarith [(Bench_mem (n := n) (k := k) hF hkn).2]
  have := le_iInf₂ h1
  rwa [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))] at this

/-- Left inequality of (E-1). -/
theorem secant_lower : value lam₁ 𝓒 + ((k * a * (lam₂ - lam₁) : ℝ) : EReal) ≤ value lam₂ 𝓒 := by
  refine le_iInf₂ fun M hM => ?_
  have h1 : worstLoss lam₁ M ≤ worstLoss lam₂ M - ((k * a * (lam₂ - lam₁) : ℝ) : EReal) := by
    refine iSup₂_le fun F hF => ?_
    rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    refine le_trans ?_ (le_iSup₂ (f := fun F _ => loss lam₂ M F) F hF)
    rw [loss_weight M F lam₁ lam₂]
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
    nlinarith [(Bench_mem (n := n) (k := k) hF hkn).1]
  rw [← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
  exact (iInf₂_le M hM).trans h1

end secant

/-! ### Ratio guarantees and losses -/

/-- `Rev ≥ α Bench` is the same as nonpositive loss at weight `α`. -/
theorem loss_le_iff (M : Mechanism n k a b) (F : Measure ℝ) (α ε : ℝ) :
    loss α M F ≤ (ε : EReal) ↔ ((α * Bench n k F - ε : ℝ) : EReal) ≤ Rev M F := by
  unfold loss
  generalize α * Bench n k F = u
  induction Rev M F with
  | bot =>
    rw [EReal.coe_sub_bot]
    exact ⟨fun h => absurd (top_le_iff.1 h) (EReal.coe_ne_top _), fun h => absurd (le_bot_iff.1 h) (EReal.coe_ne_bot _)⟩
  | top => rw [show (u : EReal) - ⊤ = ⊥ from by simp [sub_eq_add_neg]]; exact ⟨fun _ => le_top, fun _ => bot_le⟩
  | coe x => norm_cast; constructor <;> intro h <;> linarith

theorem le_ratio_iff {F : Measure ℝ} (hF : 0 < Bench n k F) (M : Mechanism n k a b) (α : ℝ) :
    ((α : ℝ) : EReal) ≤ Rev M F / ((Bench n k F : ℝ) : EReal) ↔ loss α M F ≤ 0 := by
  have h1 : (0 : EReal) < ((Bench n k F : ℝ) : EReal) := EReal.coe_pos.2 hF
  rw [EReal.le_div_iff_mul_le h1 (EReal.coe_ne_top _), ← EReal.coe_mul]
  have := loss_le_iff M F α 0
  rw [sub_zero] at this
  exact this.symm

theorem ratio_le_iff {F : Measure ℝ} (hF : 0 < Bench n k F) (M : Mechanism n k a b) (α : ℝ) :
    Rev M F / ((Bench n k F : ℝ) : EReal) ≤ ((α : ℝ) : EReal) ↔ 0 ≤ loss α M F := by
  have h1 : (0 : EReal) < ((Bench n k F : ℝ) : EReal) := EReal.coe_pos.2 hF
  rw [EReal.div_le_iff_le_mul h1 (EReal.coe_ne_top _), ← EReal.coe_mul, mul_comm (Bench n k F)]
  unfold loss
  generalize α * Bench n k F = u
  induction Rev M F with
  | bot => rw [EReal.coe_sub_bot]; exact ⟨fun _ => le_top, fun _ => bot_le⟩
  | top =>
    rw [show (u : EReal) - ⊤ = ⊥ from by simp [sub_eq_add_neg]]
    exact ⟨fun h => absurd (top_le_iff.1 h) (EReal.coe_ne_top _), fun h => absurd (le_bot_iff.1 h) (by simp)⟩
  | coe x => norm_cast; constructor <;> intro h <;> linarith

section positive
variable (ha : 0 < a) (hk : 1 ≤ k) (hkn : k ≤ n)
include ha hk hkn

theorem Bench_pos {F : Measure ℝ} (hF : IsLaw a b F) : 0 < Bench n k F := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact (mul_pos hk' ha).trans_le (Bench_mem hF hkn).1

/-- With a positive floor, a ratio guarantee is a guarantee of nonpositive loss. -/
theorem le_worstRatio_iff (M : Mechanism n k a b) (α : ℝ) :
    ((α : ℝ) : EReal) ≤ worstRatio M ↔ worstLoss α M ≤ 0 := by
  unfold worstRatio worstLoss
  constructor
  · intro h
    refine iSup₂_le fun F hF => ?_
    have hp := Bench_pos (n := n) (k := k) ha hk hkn hF
    exact (le_ratio_iff hp M α).1 (h.trans (iInf₂_le (f := fun F _ => Rev M F / ((Bench n k F : ℝ) : EReal)) F ⟨hF, hp⟩))
  · intro h
    refine le_iInf₂ fun F hF => (le_ratio_iff hF.2 M α).2 ?_
    exact (le_iSup₂ (f := fun F (_ : F ∈ Laws a b) => loss α M F) F hF.1).trans h

variable (𝓒 : Set (Mechanism n k a b))

/-- **The ratio is the zero of the value.** -/
theorem ratio_eq_of_zero (h : value α 𝓒 = 0) : ratio 𝓒 = ((α : ℝ) : EReal) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hka := mul_pos hk' ha
  refine le_antisymm (iSup₂_le fun M hM => ?_) ?_
  · by_contra hcon
    push Not at hcon
    obtain ⟨β, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
    rw [EReal.coe_lt_coe_iff] at h1
    have h3 := (le_worstRatio_iff ha hk hkn M β).1 h2.le
    have h4 := secant_lower hkn h1.le 𝓒
    rw [h, zero_add] at h4
    have h5 := (h4.trans (iInf₂_le M hM)).trans h3
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h5
    have : 0 < k * a * (β - α) := mul_pos hka (sub_pos.2 h1)
    linarith
  · refine le_of_forall_lt fun x hx => ?_
    obtain ⟨β, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hx
    rw [EReal.coe_lt_coe_iff] at h2
    have h3 : value α 𝓒 < ((k * a * (α - β) : ℝ) : EReal) := by
      rw [h, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact mul_pos hka (sub_pos.2 h2)
    unfold value at h3
    simp only [iInf_lt_iff] at h3
    obtain ⟨M, hM, h4⟩ := h3
    refine h1.trans_le (le_trans ?_ (le_iSup₂ (f := fun M _ => worstRatio M) M hM))
    rw [le_worstRatio_iff ha hk hkn]
    refine iSup₂_le fun F hF => ?_
    have h5 := (le_iSup₂ (f := fun F (_ : F ∈ Laws a b) => loss α M F) F hF).trans h4.le
    rw [loss_le_iff] at h5
    rw [← EReal.coe_zero, loss_le_iff]
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h5
    nlinarith [(Bench_mem (n := n) (k := k) hF hkn).1]

/-- A seller whose worst loss is at most `ε` at the zero guarantees the ratio up to `ε/(ka)`. -/
theorem near_optimal {M : Mechanism n k a b} {ε : ℝ} (hε : 0 ≤ ε) (h : worstLoss α M ≤ (ε : EReal)) :
    ((α - ε / (k * a) : ℝ) : EReal) ≤ worstRatio M := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hka := mul_pos hk' ha
  rw [le_worstRatio_iff ha hk hkn]
  refine iSup₂_le fun F hF => ?_
  have h5 := (le_iSup₂ (f := fun F (_ : F ∈ Laws a b) => loss α M F) F hF).trans h
  rw [loss_le_iff] at h5
  rw [← EReal.coe_zero, loss_le_iff]
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) h5
  have h6 := mul_le_mul_of_nonneg_left (Bench_mem (n := n) (k := k) hF hkn).1 (div_nonneg hε hka.le)
  rw [div_mul_cancel₀ _ hka.ne'] at h6
  linarith

/-- An auction is ratio optimal exactly when it attains the zero of the value. -/
theorem ratio_optimal_iff (h : value α 𝓒 = 0) {M : Mechanism n k a b} (hM : M ∈ 𝓒) :
    worstRatio M = ratio 𝓒 ↔ IsOptimal α 𝓒 M := by
  rw [ratio_eq_of_zero ha hk hkn 𝓒 h]
  have h1 : worstRatio M ≤ ((α : ℝ) : EReal) := by
    rw [← ratio_eq_of_zero ha hk hkn 𝓒 h]; exact le_iSup₂ (f := fun M _ => worstRatio M) M hM
  have h2 : 0 ≤ worstLoss α M := h ▸ iInf₂_le M hM
  constructor
  · intro he
    exact ⟨hM, by rw [h]; exact le_antisymm ((le_worstRatio_iff ha hk hkn M α).1 he.ge) h2⟩
  · intro he
    exact le_antisymm h1 ((le_worstRatio_iff ha hk hkn M α).2 (he.2.trans h).le)

/-- A saddle point at the zero is a saddle point for the ratio. -/
theorem ratio_saddle {M : Mechanism n k a b} {F : Measure ℝ} (hF : F ∈ Laws a b)
    (h1 : ∀ F' ∈ Laws a b, loss α M F' ≤ 0) (h2 : ∀ M' ∈ 𝓒, 0 ≤ loss α M' F) (hM : M ∈ 𝓒) :
    Rev M F / ((Bench n k F : ℝ) : EReal) = ((α : ℝ) : EReal) ∧
    (∀ F' ∈ Laws a b, ((α : ℝ) : EReal) ≤ Rev M F' / ((Bench n k F' : ℝ) : EReal)) ∧
    ∀ M' ∈ 𝓒, Rev M' F / ((Bench n k F : ℝ) : EReal) ≤ ((α : ℝ) : EReal) := by
  have h3 : ∀ F' ∈ Laws a b, ((α : ℝ) : EReal) ≤ Rev M F' / ((Bench n k F' : ℝ) : EReal) := fun F' hF' =>
    (le_ratio_iff (Bench_pos ha hk hkn hF') M α).2 (h1 F' hF')
  have h4 : ∀ M' ∈ 𝓒, Rev M' F / ((Bench n k F : ℝ) : EReal) ≤ ((α : ℝ) : EReal) := fun M' hM' =>
    (ratio_le_iff (Bench_pos ha hk hkn hF) M' α).2 (h2 M' hM')
  exact ⟨le_antisymm (h4 M hM) (h3 F hF), h3, h4⟩

/-- A class whose value is given by a real function has at most one zero, and between weights where the
value is negative and positive it has one. -/
theorem existsUnique_zero {V : ℝ → ℝ} (hV : ∀ l ∈ Set.Icc (0 : ℝ) 1, value l 𝓒 = ((V l : ℝ) : EReal))
    (h0 : V 0 < 0) (h1 : 0 < V 1) : ∃! α, α ∈ Set.Ioo (0 : ℝ) 1 ∧ value α 𝓒 = 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hka := mul_pos hk' ha
  have hlow : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y → V x + k * a * (y - x) ≤ V y := by
    intro x hx y hy hxy
    have := secant_lower hkn hxy 𝓒
    rw [hV x hx, hV y hy] at this
    exact_mod_cast this
  have hup : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y → V y ≤ V x + k * b * (y - x) := by
    intro x hx y hy hxy
    have := secant_upper hkn hxy 𝓒
    rw [hV x hx, hV y hy] at this
    exact_mod_cast this
  have hcont : ContinuousOn V (Set.Icc 0 1) := by
    have : LipschitzOnWith (Real.toNNReal |k * b|) V (Set.Icc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq, Real.dist_eq]
      wlog hxy : x ≤ y generalizing x y with H
      · rw [abs_sub_comm, abs_sub_comm x]; exact H y hy x hx (le_of_not_ge hxy)
      have e1 := hlow x hx y hy hxy
      have e2 := hup x hx y hy hxy
      have e3 : 0 ≤ k * a * (y - x) := mul_nonneg hka.le (sub_nonneg.2 hxy)
      have e4 := mul_le_mul_of_nonneg_right (le_abs_self (k * b)) (sub_nonneg.2 hxy)
      rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_le]
      constructor <;> linarith
    exact this.continuousOn
  obtain ⟨α, hα, hz⟩ := intermediate_value_Ioo zero_le_one hcont ⟨h0, h1⟩
  refine ⟨α, ⟨hα, by rw [hV α ⟨hα.1.le, hα.2.le⟩, hz]; rfl⟩, ?_⟩
  rintro β ⟨hβ, hβz⟩
  have := ratio_eq_of_zero ha hk hkn 𝓒 hβz
  rw [ratio_eq_of_zero ha hk hkn 𝓒 (α := α) (by rw [hV α ⟨hα.1.le, hα.2.le⟩, hz]; rfl)] at this
  exact (EReal.coe_injective this).symm

/-- If the value at `α` is positive, the class cannot guarantee the ratio `α`, even approximately. -/
theorem ratio_lt_of_pos (hb : a ≤ b) (h : 0 < value α 𝓒) : ratio 𝓒 < ((α : ℝ) : EReal) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkb : 0 < k * b := mul_pos hk' (ha.trans_le hb)
  obtain ⟨η, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at h1
  have h3 : ratio 𝓒 ≤ ((α - η / (k * b) : ℝ) : EReal) := by
    refine iSup₂_le fun M hM => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨β, h4, h5⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
    rw [EReal.coe_lt_coe_iff] at h4
    have h6 := (le_worstRatio_iff ha hk hkn M β).1 h5.le
    rcases le_total β α with h7 | h7
    · have h8 := secant_upper hkn h7 𝓒
      have h9 : value β 𝓒 ≤ ((0 : ℝ) : EReal) := by rw [EReal.coe_zero]; exact (iInf₂_le M hM).trans h6
      have h10 := h2.le.trans (h8.trans (add_le_add_left h9 _))
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h10
      have h11 : η / (k * b) ≤ α - β := by rw [div_le_iff₀ hkb]; linarith
      linarith
    · have h8 := secant_lower hkn h7 𝓒
      have h9 : value β 𝓒 ≤ ((0 : ℝ) : EReal) := by rw [EReal.coe_zero]; exact (iInf₂_le M hM).trans h6
      have h10 := (add_le_add_left h2.le _).trans (h8.trans h9)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h10
      have := mul_nonneg (mul_pos hk' ha).le (sub_nonneg.2 h7)
      linarith
  refine h3.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  have := div_pos h1 hkb
  linarith

/-- If the value at `α` is negative, the class guarantees a ratio strictly above `α`. -/
theorem lt_ratio_of_neg (hb : a ≤ b) (h : value α 𝓒 < 0) : ((α : ℝ) : EReal) < ratio 𝓒 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkb : 0 < k * b := mul_pos hk' (ha.trans_le hb)
  obtain ⟨η, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at h2
  unfold value at h1
  simp only [iInf_lt_iff] at h1
  obtain ⟨M, hM, h4⟩ := h1
  have h5 : ((α - η / (k * b) : ℝ) : EReal) ≤ worstRatio M := by
    rw [le_worstRatio_iff ha hk hkn]
    refine iSup₂_le fun F hF => ?_
    have h5 := (le_iSup₂ (f := fun F (_ : F ∈ Laws a b) => loss α M F) F hF).trans h4.le
    rw [loss_le_iff] at h5
    rw [← EReal.coe_zero, loss_le_iff]
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h5
    have h6 := mul_le_mul_of_nonpos_left (Bench_mem (n := n) (k := k) hF hkn).2 (div_neg_of_neg_of_pos h2 hkb).le
    rw [div_mul_cancel₀ _ hkb.ne'] at h6
    linarith
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) (h5.trans (le_iSup₂ (f := fun M _ => worstRatio M) M hM))
  have := div_neg_of_neg_of_pos h2 hkb
  linarith

end positive

/-! ### Nonpositive weights (from an earlier version of the paper) -/

/-- The no-reserve auction earns at least `ka` against every law. -/
theorem Rev_floor_ge (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) {F : Measure ℝ} (hF : IsLaw a b F) :
    ((k * a : ℝ) : EReal) ≤ Rev (vick n k ha hab hkn a ⟨le_rfl, hab⟩).toMechanism F := by
  haveI := hF.prob
  rw [Rev_vick ha hab hkn _ hF, EReal.coe_le_coe_iff, wtail_eq_one_of_le hF le_rfl, A_one hkn]
  have : 0 ≤ ∫ t in a..b, C n k (tail F t) := intervalIntegral.integral_nonneg hab fun t _ =>
    C_nonneg (tail_mem F t).1 (tail_mem F t).2
  linarith

/-- Against a point mass at the floor no seller earns more than `ka`. -/
theorem Rev_dirac_le (hab : a ≤ b) (ha : 0 ≤ a) (M : Mechanism n k a b) (hkn : k ≤ n) :
    Rev M (Measure.dirac a) ≤ ((k * a : ℝ) : EReal) ∧ Bench n k (Measure.dirac a) = k * a := by
  have hF := isLaw_dirac (a := a) (b := b) (t := a) ⟨le_rfl, hab⟩
  have hF' := isLaw_dirac (a := a) (b := a) (t := a) ⟨le_rfl, le_rfl⟩
  have h1 := Bench_mem (n := n) (k := k) hF' hkn
  refine ⟨?_, le_antisymm h1.2 h1.1⟩
  haveI := hF.prob
  have h2 : eexp (iid n (Measure.dirac a)) (fun v => ∑ i, M.p v i) ≤
      eexp (iid n (Measure.dirac a)) fun _ => (k * a : ℝ) := by
    refine eexp_mono_ae ?_
    filter_upwards [hF.ae_box (n := n), hF'.ae_box (n := n)] with v hv hv'
    have hva : ∀ i, v i = a := fun i => le_antisymm (hv' i).2 (hv' i).1
    calc ∑ i, M.p v i ≤ ∑ i, a * M.x v i := Finset.sum_le_sum fun i _ => by
          have := M.ir v hv i; rw [hva i] at this; linarith
      _ = a * ∑ i, M.x v i := by rw [Finset.mul_sum]
      _ ≤ a * k := mul_le_mul_of_nonneg_left (M.feasible v hv) ha
      _ = _ := by ring
  refine h2.trans ?_
  rw [eexp_of_integrable (integrable_const _)]; simp

/-- For `λ≤0`, every class containing the no-reserve auction has value `ka(λ-1)`. -/
theorem value_nonpos (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (hlam : lam ≤ 0) (𝓒 : Set (Mechanism n k a b))
    (h𝓒 : noReserve n k a b ⊆ 𝓒) : value lam 𝓒 = ((k * a * (lam - 1) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun M _ => ?_)
  · refine (iInf₂_le _ (h𝓒 (mem_noReserve_iff.2 ⟨ha, hab, hkn, rfl⟩))).trans (iSup₂_le fun F hF => ?_)
    rw [loss_le_iff]
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (Rev_floor_ge ha hab hkn hF)
    nlinarith [(Bench_mem (n := n) (k := k) hF hkn).1]
  · obtain ⟨h1, h2⟩ := Rev_dirac_le hab ha M hkn
    refine le_trans ?_ (le_iSup₂ (f := fun F (_ : F ∈ Laws a b) => loss lam M F) _
      (isLaw_dirac (a := a) (b := b) (t := a) ⟨le_rfl, hab⟩))
    unfold loss
    rw [h2, show k * a * (lam - 1) = lam * (k * a) - k * a by ring, EReal.coe_sub]
    exact EReal.sub_le_sub le_rfl h1

/-- If `a=b`, the value of every class containing the no-reserve auction is `ka(λ-1)`, for every weight. -/
theorem value_degenerate (ha : 0 ≤ a) (hkn : k ≤ n) (lam : ℝ) (𝓒 : Set (Mechanism n k a a))
    (h𝓒 : noReserve n k a a ⊆ 𝓒) : value lam 𝓒 = ((k * a * (lam - 1) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun M _ => ?_)
  · refine (iInf₂_le _ (h𝓒 (mem_noReserve_iff.2 ⟨ha, le_rfl, hkn, rfl⟩))).trans (iSup₂_le fun F hF => ?_)
    rw [loss_le_iff]
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (Rev_floor_ge ha le_rfl hkn hF)
    have h1 := Bench_mem (n := n) (k := k) hF hkn
    have h2 : Bench n k F = k * a := le_antisymm h1.2 h1.1
    rw [h2]; linarith
  · obtain ⟨h1, h2⟩ := Rev_dirac_le le_rfl ha M hkn
    refine le_trans ?_ (le_iSup₂ (f := fun F (_ : F ∈ Laws a a) => loss lam M F) _
      (isLaw_dirac (a := a) (b := a) (t := a) ⟨le_rfl, le_rfl⟩))
    unfold loss
    rw [h2, show k * a * (lam - 1) = lam * (k * a) - k * a by ring, EReal.coe_sub]
    exact EReal.sub_le_sub le_rfl h1

/-- If `a=b>0`, the ratio of every class containing the no-reserve auction is one. -/
theorem ratio_degenerate (ha : 0 < a) (hk : 1 ≤ k) (hkn : k ≤ n) (𝓒 : Set (Mechanism n k a a))
    (h𝓒 : noReserve n k a a ⊆ 𝓒) : ratio 𝓒 = 1 := by
  have := ratio_eq_of_zero ha hk hkn 𝓒 (α := 1) (by rw [value_degenerate ha.le hkn 1 𝓒 h𝓒]; simp)
  simpa using this

end RMUA
