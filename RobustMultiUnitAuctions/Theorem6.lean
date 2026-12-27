import RobustMultiUnitAuctions.Ratio
import RobustMultiUnitAuctions.Transitions
import RobustMultiUnitAuctions.Theorem5

/-!
# Theorem 6: the unrestricted ratio

The general facts are for any class that contains the no-reserve auction, with a positive floor.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam α q x : ℝ}

/-! ### Existence of the zero for every class -/

section general
variable (ha : 0 < a) (hab : a ≤ b) (hk : 1 ≤ k) (hkn : k ≤ n) {𝓒 : Set (Mechanism n k a b)}
  (h𝓒 : noReserve n k a b ⊆ 𝓒)
include ha hab hk hkn h𝓒

/-- The value is finite for every class containing the no-reserve auction and every weight. -/
theorem value_real (lam : ℝ) : ∃ V : ℝ, value lam 𝓒 = ((V : ℝ) : EReal) := by
  have h0 : value 0 𝓒 = ((k * a * (0 - 1) : ℝ) : EReal) := value_nonpos ha.le hab hkn le_rfl 𝓒 h𝓒
  rcases le_total lam 0 with h | h
  · exact ⟨_, value_nonpos ha.le hab hkn h 𝓒 h𝓒⟩
  · have h1 := secant_upper hkn h 𝓒
    have h2 := secant_lower hkn h 𝓒
    rw [h0, ← EReal.coe_add] at h1 h2
    refine ⟨(value lam 𝓒).toReal, (EReal.coe_toReal ?_ ?_).symm⟩
    · exact (h1.trans_lt (EReal.coe_lt_top _)).ne
    · exact ((EReal.bot_lt_coe _).trans_le h2).ne'

/-- **Each value has a unique zero in `(0,1)`**, and the zero is the ratio of the class. The hypothesis
says that the unrestricted value at weight one is positive. -/
theorem ratio_zero (h1 : 0 < value 1 (univ : Set (Mechanism n k a b))) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, value α 𝓒 = 0 ∧ ratio 𝓒 = ((α : ℝ) : EReal) ∧
      ∀ β, value β 𝓒 = 0 → β = α := by
  choose V hV using fun l => value_real ha hab hk hkn h𝓒 l
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 : V 0 < 0 := by
    have := (hV 0).symm.trans (value_nonpos ha.le hab hkn le_rfl 𝓒 h𝓒)
    rw [EReal.coe_eq_coe_iff] at this
    rw [this]; have := mul_pos hk' ha; linarith
  have h2 : 0 < V 1 := by
    have := h1.trans_le (value_mono (subset_univ 𝓒))
    rw [hV 1, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at this; exact this
  obtain ⟨α, ⟨hα, hz⟩, -⟩ := existsUnique_zero ha hk hkn 𝓒 (fun l _ => hV l) h0 h2
  have hr := ratio_eq_of_zero ha hk hkn 𝓒 hz
  exact ⟨α, hα, hz, hr, fun β hβ =>
    EReal.coe_injective ((ratio_eq_of_zero ha hk hkn 𝓒 hβ).symm.trans hr)⟩

/-- Sign test: the ratio of the class exceeds, equals or falls short of `α` as the value at `α` is
negative, zero or positive. -/
theorem ratio_sign (α : ℝ) :
    (((α : ℝ) : EReal) < ratio 𝓒 ↔ value α 𝓒 < 0) ∧ (ratio 𝓒 = ((α : ℝ) : EReal) ↔ value α 𝓒 = 0) ∧
      (ratio 𝓒 < ((α : ℝ) : EReal) ↔ 0 < value α 𝓒) := by
  have h1 := fun h => lt_ratio_of_neg (α := α) ha hk hkn 𝓒 hab h
  have h2 := fun h => ratio_eq_of_zero (α := α) ha hk hkn 𝓒 h
  have h3 := fun h => ratio_lt_of_pos (α := α) ha hk hkn 𝓒 hab h
  refine ⟨⟨fun h => ?_, h1⟩, ⟨fun h => ?_, h2⟩, ⟨fun h => ?_, h3⟩⟩ <;>
    rcases lt_trichotomy (value α 𝓒) 0 with h4 | h4 | h4
  · exact h4
  · exact absurd (h2 h4) h.ne'
  · exact absurd (h3 h4) h.not_gt
  · exact absurd h (h1 h4).ne'
  · exact h4
  · exact absurd h (h3 h4).ne
  · exact absurd (h1 h4) h.not_gt
  · exact absurd (h2 h4) h.ne
  · exact h4

end general

/-! ### The low regime cannot arise -/

section unres
variable (hk : 1 ≤ k) (hkn : k < n)
include hk hkn

theorem A_lt_W (hx : 0 < x) (hx1 : x < 1) : A n k x < W n k x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have := mul_pos (mul_pos hn hx) (I_pos (n := n) hk hx hx1)
  unfold W; linarith

theorem aLow_lt_pZero (hlam : 0 < lam) : aLow n k lam < pZero n k lam := by
  have := aZero_order (n := n) hk hkn hlam
  exact this.1.trans this.2.1

/-- `λW-A` is positive on `(0,a̲]`. -/
theorem lamW_sub_A_pos (hlam : 0 < lam) (h0 : 0 < q) (hq : q ≤ aLow n k lam) :
    0 < lam * W n k q - A n k q := by
  have hr := aLow_spec hk hkn hlam
  have hp := pZero_spec hk hkn hlam
  have hlt := aLow_lt_pZero hk hkn hlam
  have hq1 := hq.trans_lt hr.1.2
  have h1 : Theta n k lam q ≤ 0 := by
    by_contra h; push Not at h
    exact absurd ((Theta_pos_iff hk hkn hlam ⟨h0, hq1⟩).1 h) (not_lt.2 hq)
  have h2 := B_strictMono hk hkn hlam ⟨le_rfl, hp.1.1.le⟩ ⟨h0.le, hq.trans hlt.le⟩ h0
  rw [B_zero] at h2
  have h3 := A_sub_C (n := n) (k := k) q
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold B at h2
  unfold Theta at h1
  unfold W
  nlinarith [mul_nonneg (mul_pos hn h0).le (sub_nonneg.2 (sub_nonpos.1 h1))]

/-- `λW-A` increases strictly on `(0,a̲]`. -/
theorem lamW_sub_A_strictMono (hlam : 0 < lam) :
    StrictMonoOn (fun q => lam * W n k q - A n k q) (Set.Ioc 0 (aLow n k lam)) := by
  have hr := aLow_spec hk hkn hlam
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : ∀ q ∈ Set.Ioc 0 (aLow n k lam),
      HasDerivAt (fun q => lam * W n k q - A n k q) (-(n * Theta n k lam q)) q := fun q hq => by
    refine (((hasDerivAt_W hq.1).const_mul lam).sub (hasDerivAt_A q)).congr_deriv ?_
    unfold Theta; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
    fun q hq => ?_
  rw [interior_Ioc] at hq
  rw [(hd q ⟨hq.1, hq.2.le⟩).deriv, Theta_eq hk hq.1.le (hq.2.trans hr.1.2), ← mul_neg]
  refine mul_pos hn ?_
  have h2 := HV_strictAntiOn hk hkn ⟨hq.1, hq.2.trans hr.1.2⟩ hr.1 hq.2
  have h3 := mul_lt_mul_of_pos_left h2 hlam
  rw [hr.2] at h3
  have h4 := D_pos (n := n) hk hq.1.le (hq.2.trans hr.1.2)
  nlinarith

/-- `λW-A` tends to zero at the origin. -/
theorem tendsto_lamW_sub_A : Tendsto (fun q => lam * W n k q - A n k q) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (A n k) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_A (n := n) (k := k)).tendsto 0
    rw [A_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun q => q * I n k q) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun q : ℝ => -(q * Real.log q)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_mul_log.tendsto 0).neg
      simp only [zero_mul, neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_ <;>
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
    · exact mul_nonneg hq.1.le (I_pos hk hq.1 hq.2).le
    · have h3 : I n k q ≤ -Real.log q := by
        have h4 : ∫ z in q..1, z⁻¹ = -Real.log q := by
          rw [integral_inv_of_pos hq.1 one_pos, one_div, Real.log_inv]
        rw [← h4]
        refine intervalIntegral.integral_mono_on hq.2.le (Ddiv_intervalIntegrable hq.1 one_pos)
          (intervalIntegral.intervalIntegrable_inv (fun z hz => ?_) continuousOn_id) fun z hz => ?_
        · rw [uIcc_of_le hq.2.le] at hz; exact (hq.1.trans_le hz.1).ne'
        · have hz0 := hq.1.trans_le hz.1
          rw [div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_pos.2 hz0).le (D_le_one hz0.le hz.2)
      have := mul_le_mul_of_nonneg_left h3 hq.1.le
      linarith
  have h3 := ((h1.add (h2.const_mul (n : ℝ))).const_mul lam).sub h1
  simp only [mul_zero, add_zero, sub_zero] at h3
  refine h3.congr fun q => ?_
  unfold W; ring

theorem Vopt_low_pos (hlam : 0 < lam) (h : a ≤ aLow n k lam) : 0 < Vopt n k lam a := by
  obtain ⟨e1, -, e3⟩ := table_low hk hkn hlam h
  have := lamW_sub_A_pos hk hkn hlam (aLow_spec hk hkn hlam).1.1 le_rfl
  rw [Vopt, e1, e3]; linarith

theorem Vopt_one_pos (ha1 : a < 1) : 0 < Vopt n k 1 a := by
  have hx := xOpt_mem (a := a) hk hkn one_pos ha1
  have hc := cOpt_lt_one (a := a) hk hkn one_pos ha1
  have h1 := A_lt_W hk hkn hx.1 hx.2
  have := mul_pos (sub_pos.2 hc) (sub_pos.2 h1)
  unfold Vopt; linarith

theorem value_one_pos (ha0 : 0 ≤ a) (ha1 : a < 1) : 0 < value 1 (univ : Set (Mechanism n k a 1)) := by
  rw [value_univ hk hkn one_pos ha0 ha1, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact Vopt_one_pos hk hkn ha1

/-! ### Theorem 6 -/

/-- `α₀(q)=A(q)/W(q)`. -/
noncomputable def alphaZero (n k : ℕ) (q : ℝ) : ℝ := A n k q / W n k q
/-- `Λ(q)=1/H_P(q)`. -/
noncomputable def LamP (n k : ℕ) (q : ℝ) : ℝ := 1 / HP n k q

theorem HP_pos (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < HP n k q :=
  (HV_pos hk hq.1 hq.2).trans (HV_lt_HP hk hkn hq.1 hq.2)

theorem LamP_pos (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < LamP n k q := one_div_pos.2 (HP_pos hk hkn hq)

theorem LamP_strictMono : StrictMonoOn (LamP n k) (Set.Ioo 0 1) := fun q hq z hz hqz =>
  one_div_lt_one_div_of_lt (HP_pos hk hkn hz) (HP_strictAntiOn hk hkn hq hz hqz)

theorem alphaZero_mem (hq : q ∈ Set.Ioo (0 : ℝ) 1) : alphaZero n k q ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 := A_pos hk (by omega : 1 ≤ n) hq.1 hq.2.le
  have h2 := A_lt_W hk hkn hq.1 hq.2
  exact ⟨div_pos h1 (h1.trans h2), (div_lt_one (h1.trans h2)).2 h2⟩

/-- `α₀-Λ` has the sign of `S`. -/
theorem alphaZero_sub_LamP (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, alphaZero n k q - LamP n k q = c * Sf n k q := by
  have hA := A_pos hk (by omega : 1 ≤ n) hq.1 hq.2.le
  have hW := hA.trans (A_lt_W hk hkn hq.1 hq.2)
  have hJ := J_pos hk hkn hq.1.le hq.2
  have hIL : 0 < I n k q - L n k q := by
    rw [← HP_mul_J hk hkn hq.1.le hq.2]; exact mul_pos (HP_pos hk hkn hq) hJ
  have hT := Tf_pos hk hkn hq.1 hq.2
  refine ⟨(1 - q) * Tf n k q / (W n k q * (I n k q - L n k q)), ?_, ?_⟩
  · have := sub_pos.2 hq.2; positivity
  · have h := cross_eq hk hkn hq.1 hq.2
    unfold alphaZero LamP HP
    rw [one_div_div, div_sub_div _ _ hW.ne' hIL.ne', h]; ring

/-- The unique crossing of `α₀` and `Λ` (Appendix E.2). -/
theorem tau_crossing : ∃ τ ∈ Set.Ioo (0 : ℝ) 1, alphaZero n k τ = LamP n k τ ∧
    (∀ q ∈ Set.Ioo 0 τ, LamP n k q < alphaZero n k q) ∧
    ∀ q ∈ Set.Ioo τ 1, alphaZero n k q < LamP n k q := by
  obtain ⟨τ, hτ, h0, h1, h2⟩ := Sf_crossing hk hkn
  refine ⟨τ, hτ, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨c, hc, h⟩ := alphaZero_sub_LamP hk hkn hτ
    rw [h0, mul_zero] at h; linarith
  · obtain ⟨c, hc, h⟩ := alphaZero_sub_LamP hk hkn ⟨hq.1, hq.2.trans hτ.2⟩
    have := mul_pos hc (h1 q hq); linarith
  · obtain ⟨c, hc, h⟩ := alphaZero_sub_LamP hk hkn ⟨hτ.1.trans hq.1, hq.2⟩
    have := mul_neg_of_pos_of_neg hc (h2 q hq); linarith

theorem existsUnique_tau : ∃! τ, τ ∈ Set.Ioo (0 : ℝ) 1 ∧ alphaZero n k τ = LamP n k τ := by
  obtain ⟨τ, hτ, h0, h1, h2⟩ := tau_crossing hk hkn
  refine ⟨τ, ⟨hτ, h0⟩, ?_⟩
  rintro q ⟨hq, h⟩
  rcases lt_trichotomy q τ with h3 | h3 | h3
  · exact absurd h (h1 q ⟨hq.1, h3⟩).ne'
  · exact h3
  · exact absurd h (h2 q ⟨h3, hq.2⟩).ne

theorem aHigh_LamP (hq : q ∈ Set.Ioo (0 : ℝ) 1) : aHigh n k (LamP n k q) = q :=
  (aHigh_unique hk hkn (LamP_pos hk hkn hq) hq (one_div_mul_cancel (HP_pos hk hkn hq).ne')).symm

theorem LamP_aHigh (hlam : 0 < lam) : LamP n k (aHigh n k lam) = lam := by
  have h := aHigh_spec hk hkn hlam
  rw [LamP, div_eq_iff (HP_pos hk hkn h.1).ne', h.2]

theorem le_aHigh_iff (hlam : 0 < lam) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    a ≤ aHigh n k lam ↔ LamP n k a ≤ lam := by
  have h := aHigh_spec hk hkn hlam
  conv_rhs => rw [← LamP_aHigh hk hkn hlam]
  exact ((LamP_strictMono hk hkn).le_iff_le ha h.1).symm

/-- The equation (E-2). -/
def AlphaPool (n k : ℕ) (a x : ℝ) : Prop :=
  LamP n k x = ((a - x) / (1 - x) * k + (1 - (a - x) / (1 - x)) * A n k x) /
    ((a - x) / (1 - x) * k + (1 - (a - x) / (1 - x)) * W n k x)

theorem Vopt_pool_zero_iff (ha1 : a < 1) (hx : x ∈ Set.Ioc 0 a) :
    Vopt n k (LamP n k x) a = 0 ↔ AlphaPool n k a x := by
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt ha1⟩
  have hl := LamP_pos hk hkn hx'
  have hρ := aHigh_LamP hk hkn hx'
  obtain ⟨e1, -, e3⟩ := table_high (a := a) hk hkn hl (by rw [hρ]; exact hx.2)
  have hA := A_pos hk (by omega : 1 ≤ n) hx.1 hx'.2.le
  have hW := hA.trans (A_lt_W hk hkn hx.1 hx'.2)
  rw [Vopt, e1, e3, hρ]
  unfold AlphaPool
  set c := (a - x) / (1 - x)
  have h1x := sub_pos.2 hx'.2
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.2 hx.2) h1x.le
  have hc1 : c < 1 := by rw [div_lt_one h1x]; linarith
  have hden : 0 < c * k + (1 - c) * W n k x := by
    have : 0 < (1 - c) * W n k x := mul_pos (sub_pos.2 hc1) hW
    have : 0 ≤ c * (k : ℝ) := mul_nonneg hc0 (Nat.cast_nonneg _)
    linarith
  rw [eq_div_iff hden.ne']
  constructor <;> intro h <;> linear_combination h

/-- The pure pooling value `V(Λ(x),a)` increases strictly in `x` on `(0,a]`. -/
theorem Vopt_pool_strictMono (ha0 : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (fun x => Vopt n k (LamP n k x) a) (Set.Ioc 0 a) := by
  intro x hx y hy hxy
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt ha1⟩
  have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_lt ha1⟩
  have h1 := LamP_strictMono hk hkn hx' hy' hxy
  have h2 := secant_lower hkn.le h1.le (univ : Set (Mechanism n k a 1))
  rw [value_univ hk hkn (LamP_pos hk hkn hx') ha0.le ha1, value_univ hk hkn (LamP_pos hk hkn hy') ha0.le ha1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have := mul_pos (mul_pos hk' ha0) (sub_pos.2 h1)
  beta_reduce; linarith

/-- **Theorem 6 (an optimal ratio auction).** `τ` is the unique solution of `α₀(τ)=Λ(τ)`. For every
`0<a<1` the optimal ratio `α` lies in `(0,1)`; it is `α₀(a)` for `a≤τ`, and `Λ(x)` for `a>τ` where
`x∈(0,a)` is the unique root of (E-2). The auction and law of Theorem 1 at `λ=α` form a saddle
point for the ratio. The auction uses both formats for `a<τ` and only pooling for `a≥τ`. The ratio exceeds
that of every standard mechanism, and mandatory sale lowers it exactly for `a<τ`. -/
theorem theorem6 : ∃ τ ∈ Set.Ioo (0 : ℝ) 1, alphaZero n k τ = LamP n k τ ∧
    (∀ q ∈ Set.Ioo (0 : ℝ) 1, alphaZero n k q = LamP n k q → q = τ) ∧
    ∀ (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1), ∃ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1),
      ratio (univ : Set (Mechanism n k a 1)) = ((α : ℝ) : EReal) ∧
      value α (univ : Set (Mechanism n k a 1)) = 0 ∧
      (a ≤ τ → α = alphaZero n k a) ∧
      (τ < a → ∃ x ∈ Set.Ioo 0 a, AlphaPool n k a x ∧ (∀ y ∈ Set.Ioo 0 a, AlphaPool n k a y → y = x) ∧
        α = LamP n k x) ∧
      (aLow n k α < a ∧ (a ≤ τ ↔ a ≤ aHigh n k α) ∧ (a < τ ↔ a < aHigh n k α)) ∧
      (∀ {S : Set ℝ} (hS : FormatRule n k α (xOpt n k α a) (cOpt n k α a) S),
        let ℓ := thrLottery (thrHyp_opt (a := a) hk hkn hα.1 ha1) hS
        let M := (Mstar hk hkn hα.1 ha0.le ha1 hS).toMechanism
        let F := Fstar n k α a
        worstRatio M = ratio (univ : Set (Mechanism n k a 1)) ∧ IsLaw a 1 F ∧
        Rev M F / ((Bench n k F : ℝ) : EReal) = ((α : ℝ) : EReal) ∧
        (∀ F' ∈ Laws a 1, ((α : ℝ) : EReal) ≤ Rev M F' / ((Bench n k F' : ℝ) : EReal)) ∧
        (∀ M' : Mechanism n k a 1, Rev M' F / ((Bench n k F : ℝ) : EReal) ≤ ((α : ℝ) : EReal)) ∧
        (a < τ → ℓ.KV ≠ 0 ∧ ℓ.KP ≠ 0) ∧ (τ ≤ a → ℓ.KV = 0)) ∧
      ratio (standard n k a 1) < ((α : ℝ) : EReal) ∧
      (ratio (mandatory n k a 1) < ((α : ℝ) : EReal) ↔ a < τ) := by
  obtain ⟨τ, hτ, h0, h1, h2⟩ := tau_crossing hk hkn
  refine ⟨τ, hτ, h0, fun q hq h => (existsUnique_tau hk hkn).unique ⟨hq, h⟩ ⟨hτ, h0⟩, fun a ha0 ha1 => ?_⟩
  obtain ⟨α, hα, hz, hr, hu⟩ := ratio_zero (𝓒 := (univ : Set (Mechanism n k a 1))) ha0 ha1.le hk hkn.le
    (subset_univ _) (value_one_pos hk hkn ha0.le ha1)
  have hV : Vopt n k α a = 0 := by
    have := hz; rw [value_univ hk hkn hα.1 ha0.le ha1, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at this
    exact this
  have hrc : aLow n k α < a := by
    by_contra h; exact absurd hV (Vopt_low_pos hk hkn hα.1 (not_lt.1 h)).ne'
  have haI : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0, ha1⟩
  have hW : 0 < W n k a := (A_pos hk (by omega : 1 ≤ n) ha0 ha1.le).trans (A_lt_W hk hkn ha0 ha1)
  -- the middle regime
  have hmid : a ≤ aHigh n k α → α = alphaZero n k a := fun h => by
    rw [Vopt_eq_mid hk hkn hα.1 ⟨hrc.le, h⟩] at hV
    rw [alphaZero, eq_div_iff hW.ne']; linarith
  have hlow : a ≤ τ → α = alphaZero n k a := fun h => by
    have ha := alphaZero_mem hk hkn haI
    have h3 : LamP n k a ≤ alphaZero n k a := by
      rcases eq_or_lt_of_le h with h | h
      · rw [h, h0]
      · exact (h1 a ⟨ha0, h⟩).le
    have h4 : a ≤ aHigh n k (alphaZero n k a) := (le_aHigh_iff hk hkn ha.1 haI).2 h3
    have h6 : alphaZero n k a * W n k a - A n k a = 0 := by
      rw [alphaZero, div_mul_cancel₀ _ hW.ne', sub_self]
    have h7 : aLow n k (alphaZero n k a) < a := by
      by_contra h; exact absurd h6 (lamW_sub_A_pos hk hkn ha.1 ha0 (not_lt.1 h)).ne'
    refine (hu _ ?_).symm
    rw [value_univ hk hkn ha.1 ha0.le ha1, Vopt_eq_mid hk hkn ha.1 ⟨h7.le, h4⟩, h6]; rfl
  have hiff : a ≤ τ ↔ a ≤ aHigh n k α := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [le_aHigh_iff hk hkn hα.1 haI, hlow h]
      rcases eq_or_lt_of_le h with h | h
      · rw [h, h0]
      · exact (h1 a ⟨ha0, h⟩).le
    · by_contra hc
      have h3 := h2 a ⟨not_le.1 hc, ha1⟩
      rw [← hmid h] at h3
      exact absurd ((le_aHigh_iff hk hkn hα.1 haI).1 h) (not_le.2 h3)
  have hiff' : a < τ ↔ a < aHigh n k α := by
    have key : a = τ ↔ a = aHigh n k α := by
      constructor
      · intro h
        rw [hlow h.le, h, h0, aHigh_LamP hk hkn hτ]
      · intro h
        refine le_antisymm (hiff.2 h.le) (not_lt.1 fun hc => ?_)
        have h3 := h1 a ⟨ha0, hc⟩
        rw [← hlow hc.le] at h3
        have h4 := LamP_aHigh hk hkn hα.1
        rw [← h] at h4; linarith
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hiff, Ne, Ne, key]
  refine ⟨α, hα, hr, hz, hlow, fun h => ?_, ⟨hrc, hiff, hiff'⟩, fun {S} hS => ?_, ?_, ?_⟩
  · have hρ : aHigh n k α < a := by
      by_contra hc; exact absurd (hiff.2 (not_lt.1 hc)) (not_le.2 h)
    have hρ0 := (aHigh_spec hk hkn hα.1).1
    have hL := LamP_aHigh hk hkn hα.1
    refine ⟨aHigh n k α, ⟨hρ0.1, hρ⟩, ?_, fun y hy hy' => ?_, hL.symm⟩
    · rw [← Vopt_pool_zero_iff hk hkn ha1 ⟨hρ0.1, hρ.le⟩, hL]; exact hV
    · have hyI : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans ha1⟩
      have h3 := (Vopt_pool_zero_iff hk hkn ha1 ⟨hy.1, hy.2.le⟩).2 hy'
      have h4 : LamP n k y = α := hu _ (by
        rw [value_univ hk hkn (LamP_pos hk hkn hyI) ha0.le ha1, h3]; rfl)
      rw [← h4, aHigh_LamP hk hkn hyI]
  · intro ℓ M F
    obtain ⟨-, -, t3, -, t5, -, t7, -⟩ := theorem1 hk hkn hα.1 ha0.le ha1 hS
    rw [hV] at t3 t5
    have hF := (theorem1_law hk hkn hα.1 ha1).1
    have hs := ratio_saddle ha0 hk hkn.le univ hF t3 (fun M' _ => t5 M') (mem_univ M)
    have hf := theorem1_formats hk hkn hα.1 ha1 hS
    refine ⟨(ratio_optimal_iff ha0 hk hkn.le univ hz (mem_univ _)).2 t7, hF, hs.1, hs.2.1,
      fun M' => hs.2.2 M' (mem_univ _), fun h => (hf.2.2 hrc (hiff'.1 h)).2, fun h => hf.2.1 ?_⟩
    exact not_lt.1 fun hc => absurd (hiff'.2 hc) (not_lt.2 h)
  · refine ratio_lt_of_pos ha0 hk hkn.le _ ha1.le ?_
    rw [← hz]; exact theorem2_standard hk hkn hα.1 ha0.le ha1 hrc
  · have hc := (corollary1 (a := a) hk hkn hα.1 ha0.le ha1).2.2
    rw [hz] at hc
    rw [hiff', ← hc]
    refine ⟨fun h => ?_, fun h => ratio_lt_of_pos ha0 hk hkn.le _ ha1.le h⟩
    have h3 : 0 ≤ value α (mandatory n k a 1) := by rw [← hz]; exact value_mono (subset_univ _)
    exact lt_of_le_of_ne h3 fun h4 => h.ne (ratio_eq_of_zero ha0 hk hkn.le _ h4.symm)

end unres

end RMUA
