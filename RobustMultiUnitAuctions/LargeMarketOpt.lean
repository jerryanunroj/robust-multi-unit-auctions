import RobustMultiUnitAuctions.LargeMarket
import RobustMultiUnitAuctions.LogBounds

/-!
# Large markets: Proposition 7(ii) and the formula for the limit

The optimal ratio is the minimum over `μ∈(0,a]` of `Rn`, the bound of Lemma 1 at the equal-revenue distribution with atom `μ` and lowest value
`a`. When `k/n→θ`, this function converges to `Rlim` uniformly on `(0,a]`, with an explicit error.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a θ μ x y : ℝ}

theorem exp_lt_one_of_neg (h : x < 0) : Real.exp x < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h

/-! ### The optimal ratio as a minimum -/

/-- `R_n(μ)` in Appendix E.3, with numerator and denominator multiplied by `1-μ`. -/
noncomputable def Rn (n k : ℕ) (a μ : ℝ) : ℝ :=
  ((a - μ) * k + (1 - a) * A n k μ) / ((a - μ) * k + (1 - a) * W n k μ)

section finite
variable (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < a) (h1 : a < 1)
include hk hkn h0 h1

omit h0 in
theorem Rn_den_pos (hμ : μ ∈ Set.Ioc 0 a) : 0 < (a - μ) * k + (1 - a) * W n k μ := by
  have hμ1 := hμ.2.trans_lt h1
  have hW := (A_pos hk (by omega : 1 ≤ n) hμ.1 hμ1.le).trans (A_lt_W hk hkn hμ.1 hμ1)
  have := mul_pos (sub_pos.2 h1) hW
  have := mul_nonneg (sub_nonneg.2 hμ.2) (Nat.cast_nonneg (α := ℝ) k)
  linarith

omit hk hkn h0 in
/-- The original form of `R_n(μ)`, with `c=(a-μ)/(1-μ)`. -/
theorem Rn_eq (hμ : μ ∈ Set.Ioc 0 a) : Rn n k a μ =
    ((a - μ) / (1 - μ) * k + (1 - (a - μ) / (1 - μ)) * A n k μ) / ((a - μ) / (1 - μ) * k + (1 - (a - μ) / (1 - μ)) * W n k μ) := by
  have hμ1 : 1 - μ ≠ 0 := by have := hμ.2.trans_lt h1; linarith
  have e : ∀ z : ℝ, (a - μ) / (1 - μ) * k + (1 - (a - μ) / (1 - μ)) * z = ((a - μ) * k + (1 - a) * z) / (1 - μ) := fun z => by
    field_simp; ring
  rw [e, e, div_div_div_cancel_right₀ hμ1, Rn]

/-- No mechanism has a ratio above `R_n(μ)`. -/
theorem ratio_le_Rn (hμ : μ ∈ Set.Ioc 0 a) : ratio (univ : Set (Mechanism n k a 1)) ≤ ((Rn n k a μ : ℝ) : EReal) := by
  have hμ1 := hμ.2.trans_lt h1
  have h1μ := sub_pos.2 hμ1
  set c := (a - μ) / (1 - μ)
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.2 hμ.2) h1μ.le
  have hc1 : c < 1 := by rw [div_lt_one h1μ]; linarith
  have hu : a ≤ erU μ c := by unfold erU; simp only [c]; refine le_of_eq ?_; field_simp; ring
  have hF := isLaw_erLaw hμ.1 hμ1.le hc1 hu
  refine iSup₂_le fun M _ => ?_
  have h2 : worstRatio M ≤ Rev M (erLaw μ c) / ((Bench n k (erLaw μ c) : ℝ) : EReal) :=
    iInf₂_le (f := fun F (_ : F ∈ {F | F ∈ Laws a 1 ∧ 0 < Bench n k F}) => Rev M F / ((Bench n k F : ℝ) : EReal)) (erLaw μ c)
      ⟨hF, Bench_pos h0 hk hkn.le hF⟩
  refine h2.trans ((ratio_le_iff (Bench_pos h0 hk hkn.le hF) M _).2 ?_)
  refine le_trans (le_of_eq ?_) (psi_le_loss M hkn.le h0.le hμ.1 hμ1.le hc0 hc1 hu _)
  rw [← EReal.coe_zero, EReal.coe_eq_coe_iff]
  have hd := Rn_den_pos hk hkn h1 hμ
  have e : Rn n k a μ * ((a - μ) * k + (1 - a) * W n k μ) = (a - μ) * k + (1 - a) * A n k μ := div_mul_cancel₀ _ hd.ne'
  have ec : c * (1 - μ) = a - μ := div_mul_cancel₀ _ h1μ.ne'
  unfold psi
  apply mul_right_cancel₀ h1μ.ne'
  rw [zero_mul]
  linear_combination (-1) * e - (((Rn n k a μ) - 1) * k - (Rn n k a μ * W n k μ - A n k μ)) * ec

/-- The bound is attained: `α=min_{0<μ≤a} R_n(μ)`. -/
theorem ratio_eq_Rn : ∃ μ ∈ Set.Ioc 0 a, ratio (univ : Set (Mechanism n k a 1)) = ((Rn n k a μ : ℝ) : EReal) := by
  obtain ⟨τ, -, -, -, H⟩ := theorem6 hk hkn
  obtain ⟨α, hα, r1, -, r2, r3, -⟩ := H a h0 h1
  rcases le_or_gt a τ with h | h
  · refine ⟨a, ⟨h0, le_rfl⟩, ?_⟩
    rw [r1, r2 h, Rn, sub_self, zero_mul, zero_add, zero_add, mul_div_mul_left _ _ (sub_pos.2 h1).ne', alphaZero]
  · obtain ⟨x, hx, h2, -, h3⟩ := r3 h
    refine ⟨x, ⟨hx.1, hx.2.le⟩, ?_⟩
    rw [r1, h3, Rn_eq (n := n) (k := k) h1 ⟨hx.1, hx.2.le⟩]
    exact congrArg _ h2

end finite

/-! ### The limit of `R_n` -/

/-- `lim W/n = θμ+∫_μ^1 min(μ/t,θ) dt`. -/
noncomputable def wLim (θ μ : ℝ) : ℝ := θ * μ + ∫ t in μ..1, min (μ / t) θ

/-- The limit of `R_n`. -/
noncomputable def Rlim (θ a μ : ℝ) : ℝ := ((a - μ) * θ + (1 - a) * min μ θ) / ((a - μ) * θ + (1 - a) * wLim θ μ)

theorem ii_min (h0 : 0 < μ) (θ : ℝ) {s t : ℝ} (hs : s ∈ Set.Icc μ 1) (ht : t ∈ Set.Icc μ 1) :
    IntervalIntegrable (fun t => min (μ / t) θ) volume s t := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.inf (continuousOn_const.div continuousOn_id fun z hz => ?_) continuousOn_const)
  exact (h0.trans_le ((Set.uIcc_subset_Icc hs ht) hz).1).ne'

theorem wLim_low (h0 : 0 < μ) (h : μ ≤ θ) (hθ : θ ≤ 1) : wLim θ μ = μ * (1 + Real.log (θ / μ)) := by
  have hθ0 := h0.trans_le h
  have hm : μ ≤ μ / θ := by rw [le_div_iff₀ hθ0]; nlinarith
  have hm1 : μ / θ ≤ 1 := (div_le_one hθ0).2 h
  have hμ1 := h.trans hθ
  unfold wLim
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := μ / θ) (ii_min h0 θ ⟨le_rfl, hμ1⟩ ⟨hm, hm1⟩)
      (ii_min h0 θ ⟨hm, hm1⟩ ⟨hμ1, le_rfl⟩),
    intervalIntegral.integral_congr (g := fun _ => θ) (a := μ) fun t ht => ?_,
    intervalIntegral.integral_congr (g := fun t => μ * t⁻¹) (b := 1) fun t ht => ?_,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) one_pos]
  · rw [one_div_div, smul_eq_mul]; field_simp; ring
  · rw [uIcc_of_le hm1] at ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    beta_reduce
    rw [min_eq_left, div_eq_mul_inv]
    rw [div_le_iff₀ ht0]; have := (div_le_iff₀ hθ0).1 ht.1; linarith
  · rw [uIcc_of_le hm] at ht
    have ht0 : 0 < t := h0.trans_le ht.1
    beta_reduce
    rw [min_eq_right]
    rw [le_div_iff₀ ht0]; have := (le_div_iff₀ hθ0).1 ht.2; linarith

theorem wLim_bounds (h0 : 0 < μ) (h1 : μ ≤ 1) (hθ : 0 < θ) : min μ θ ≤ wLim θ μ ∧ θ * μ ≤ wLim θ μ ∧ wLim θ μ ≤ θ := by
  have i := ii_min h0 θ ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩
  have a1 : ∫ _t in μ..1, min μ θ ≤ ∫ t in μ..1, min (μ / t) θ :=
    intervalIntegral.integral_mono_on h1 intervalIntegrable_const i fun t ht =>
      min_le_min_right _ (by rw [le_div_iff₀ (h0.trans_le ht.1)]; nlinarith [ht.2])
  have a2 : ∫ t in μ..1, min (μ / t) θ ≤ ∫ _t in μ..1, θ :=
    intervalIntegral.integral_mono_on h1 i intervalIntegrable_const fun t _ => min_le_right _ _
  rw [intervalIntegral.integral_const, smul_eq_mul] at a1 a2
  have hm : 0 < min μ θ := lt_min h0 hθ
  have := min_le_right μ θ
  unfold wLim
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) hm.le]

theorem A_near (hn : 1 ≤ n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (θ : ℝ) :
    |A n k q / n - min q θ| ≤ 1 / (2 * √n) + |(k : ℝ) / n - θ| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn0
  have hsq := Real.mul_self_sqrt hn0.le
  have e1 : |A n k q - min (n * q) k| ≤ √n / 2 := by
    have h2 : A n k q - min (n * q) k = binE n (fun j => ((min j k : ℕ) : ℝ) - min (n * q) k) q := by
      rw [binE_sub, binE_const, A]
    have h3 : |binE n (fun j => ((min j k : ℕ) : ℝ) - min (n * q) k) q| ≤ binE n (fun j => |(j : ℝ) - n * q|) q := by
      have h4 := binE_mono (m := n) (f := fun j => ((min j k : ℕ) : ℝ) - min (n * q) k) (g := fun j => |(j : ℝ) - n * q|)
        (fun j _ => by
          beta_reduce; push_cast
          exact (le_abs_self _).trans ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))) h0 h1
      have h5 := binE_mono (m := n) (f := fun j => (-1 : ℝ) * |(j : ℝ) - n * q|) (g := fun j => ((min j k : ℕ) : ℝ) - min (n * q) k)
        (fun j _ => by
          beta_reduce; push_cast
          have := (neg_abs_le (min (j : ℝ) k - min (n * q) k))
          have h6 : |min (j : ℝ) k - min (n * q) k| ≤ |(j : ℝ) - n * q| := (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
          linarith) h0 h1
      rw [binE_const_mul] at h5
      exact abs_le.2 ⟨by linarith, h4⟩
    rw [h2]
    refine h3.trans ((binE_abs_le n h0 h1 (half_pos hs)).trans ?_)
    have h7 : (n : ℝ) * q * (1 - q) / (√n / 2) ≤ √n / 2 := by
      rw [div_le_iff₀ (half_pos hs)]
      have : √n / 2 * (√n / 2) = n / 4 := by linear_combination hsq / 4
      rw [this]; nlinarith [mul_nonneg hn0.le (sq_nonneg (q - 1 / 2))]
    linarith
  have e2 : A n k q / n - min q θ = (A n k q - min (n * q) k) / n + (min q (k / n) - min q θ) := by
    have : min ((n : ℝ) * q) k = n * min q (k / n) := by
      rw [mul_min_of_nonneg _ _ hn0.le]; congr 1; field_simp
    rw [this]; field_simp; ring
  rw [e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_min_sub_min_le_max _ _ _ _).trans (by simp)))
  rw [abs_div, abs_of_pos hn0, div_le_div_iff₀ hn0 (by positivity)]
  nlinarith

theorem W_near (hkn : k ≤ n) (hn : 1 ≤ n) (h0 : 0 < μ) (h1 : μ ≤ 1) (θ : ℝ) :
    |W n k μ / n - wLim θ μ| ≤ 1 / (2 * √n) + |(k : ℝ) / n - θ| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set ε := 1 / (2 * √n) + |(k : ℝ) / n - θ| with hε
  have hε0 : |(k : ℝ) / n - θ| ≤ ε := by rw [hε]; linarith [show 0 ≤ 1 / (2 * √(n : ℝ)) by positivity]
  have hF := isLaw_erLaw (c := 0) (a := μ) h0 h1 one_pos (by unfold erU; simp)
  haveI := hF.prob
  have e1 := Bench_erLaw (c := 0) (a := μ) (n := n) (k := k) h0 h1 one_pos hkn (by unfold erU; simp)
  rw [Bench_eq hF h1 hkn, zero_mul, zero_add, sub_zero, one_mul] at e1
  have i1 : IntervalIntegrable (fun t => A n k (tail (erLaw μ 0) t)) volume μ 1 := intervalIntegrable_comp_tail _ continuous_A _ _
  have i2 := ii_min h0 θ ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩
  have e2 : W n k μ / n - wLim θ μ = ((k : ℝ) / n - θ) * μ + ∫ t in μ..1, (A n k (tail (erLaw μ 0) t) / n - min (μ / t) θ) := by
    rw [intervalIntegral.integral_sub (i1.div_const _) i2, intervalIntegral.integral_div, ← e1]; unfold wLim; field_simp; ring
  have b : ‖∫ t in μ..1, (A n k (tail (erLaw μ 0) t) / n - min (μ / t) θ)‖ ≤ ε * |1 - μ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    have h2 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
    filter_upwards [h2] with t ht1 ht
    rw [Set.uIoc_of_le h1] at ht
    have ht0 := h0.trans ht.1
    rw [tail_erLaw_high h0 h1 one_pos (by unfold erU; simpa using ht.1.le) (lt_of_le_of_ne ht.2 ht1), sub_zero, one_mul, sub_zero]
    exact A_near hn (by positivity) ((div_le_one ht0).2 ht.1.le) θ
  rw [e2]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)] at b
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos h0]
  nlinarith

theorem quot_near {N D N₁ D₁ ε m : ℝ} (d1 : |N - N₁| ≤ ε) (d2 : |D - D₁| ≤ ε) (hN1 : N₁ ≤ D₁) (hN0 : 0 < N₁) (hm : 0 < m) (hD : m ≤ D) :
    |N / D - N₁ / D₁| ≤ 2 * ε / m := by
  have hDp := hm.trans_le hD
  have hD1 := hN0.trans_le hN1
  have hε := (abs_nonneg _).trans d1
  have e3 : N / D - N₁ / D₁ = ((N - N₁) - N₁ / D₁ * (D - D₁)) / D := by field_simp; ring
  have hq : |N₁ / D₁| ≤ 1 := by rw [abs_of_pos (div_pos hN0 hD1)]; exact (div_le_one hD1).2 hN1
  have e4 : |(N - N₁) - N₁ / D₁ * (D - D₁)| ≤ 2 * ε := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hq d2 (abs_nonneg _) zero_le_one]
  rw [e3, abs_div, abs_of_pos hDp]
  exact div_le_div₀ (by linarith) e4 hm hD

/-- `R_n` converges uniformly on `(0,a]`. -/
theorem Rn_near (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < a) (h1 : a < 1) (hθ : 0 < θ) (hμ : μ ∈ Set.Ioc 0 a) :
    |Rn n k a μ - Rlim θ a μ| ≤ 2 * (1 / (2 * √n) + |(k : ℝ) / n - θ|) / ((k : ℝ) / n * (a * (1 - a))) := by
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hμ1 := hμ.2.trans_lt h1
  have hA := A_near (k := k) hn hμ.1.le hμ1.le θ
  have hW := W_near hkn.le hn hμ.1 hμ1.le θ
  have hd := Rn_den_pos hk hkn h1 hμ
  obtain ⟨w1, w2, -⟩ := wLim_bounds hμ.1 hμ1.le hθ
  set ε := 1 / (2 * √n) + |(k : ℝ) / n - θ| with hε
  have hε0 : |(k : ℝ) / n - θ| ≤ ε := by rw [hε]; linarith [show 0 ≤ 1 / (2 * √(n : ℝ)) by positivity]
  have hε1 : 0 ≤ ε := (abs_nonneg _).trans hε0
  have hW0 : (k : ℝ) / n * μ ≤ W n k μ / n := by
    have hF := isLaw_erLaw (c := 0) (a := μ) hμ.1 hμ1.le one_pos (by unfold erU; simp)
    have e1 := Bench_erLaw (c := 0) (a := μ) (n := n) (k := k) hμ.1 hμ1.le one_pos hkn.le (by unfold erU; simp)
    have := (Bench_mem hF hkn.le).1
    rw [e1] at this
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (by linarith) hn0.le
  set N := (a - μ) * ((k : ℝ) / n) + (1 - a) * (A n k μ / n)
  set D' := (a - μ) * ((k : ℝ) / n) + (1 - a) * (W n k μ / n)
  set N₁ := (a - μ) * θ + (1 - a) * min μ θ
  set D₁ := (a - μ) * θ + (1 - a) * wLim θ μ
  have e : Rn n k a μ = N / D' := by
    unfold Rn; simp only [N, D']
    rw [← div_div_div_cancel_right₀ hn0.ne']; congr 1 <;> ring
  have ha1 := sub_pos.2 h1
  have haμ := sub_nonneg.2 hμ.2
  have hρ : 0 < (k : ℝ) / n := by positivity
  have hD : (k : ℝ) / n * (a * (1 - a)) ≤ D' := by
    simp only [D']
    have : (k : ℝ) / n * (a * (1 - a)) ≤ (a - μ) * ((k : ℝ) / n) + (1 - a) * ((k : ℝ) / n * μ) := by
      nlinarith [mul_nonneg hρ.le (mul_nonneg h0.le haμ)]
    nlinarith
  have hD0 : 0 < (k : ℝ) / n * (a * (1 - a)) := by positivity
  have hN1 : N₁ ≤ D₁ := by simp only [N₁, D₁]; linarith [mul_le_mul_of_nonneg_left w1 (sub_pos.2 h1).le]
  have hN0 : 0 < N₁ := by
    have : 0 < min μ θ := lt_min hμ.1 hθ
    simp only [N₁]; nlinarith [mul_nonneg haμ hθ.le, mul_pos ha1 this]
  have hc : (a - μ) * ε + (1 - a) * ε ≤ ε := by nlinarith [hμ.1]
  have d1 : |N - N₁| ≤ ε := by
    have : N - N₁ = (a - μ) * ((k : ℝ) / n - θ) + (1 - a) * (A n k μ / n - min μ θ) := by simp only [N, N₁]; ring
    rw [this]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg haμ, abs_of_pos ha1]
    nlinarith
  have d2 : |D' - D₁| ≤ ε := by
    have : D' - D₁ = (a - μ) * ((k : ℝ) / n - θ) + (1 - a) * (W n k μ / n - wLim θ μ) := by simp only [D', D₁]; ring
    rw [this]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg haμ, abs_of_pos ha1]
    nlinarith
  rw [e]; exact quot_near d1 d2 hN1 hN0 hD0 hD

/-- If `L` is the minimum of the limit function over `(0,a]`, then the optimal ratio converges to `L`. -/
theorem tendsto_of_min (h0 : 0 < a) (h1 : a < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {L : ℝ} (hL : ∀ μ ∈ Set.Ioc 0 a, L ≤ Rlim θ a μ)
    (hm : ∃ μ ∈ Set.Ioc 0 a, Rlim θ a μ = L) (n k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) (hlim : Tendsto n atTop atTop)
    (hρ : Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 θ)) :
    Tendsto (fun i => ratio (univ : Set (Mechanism (n i) (k i) a 1))) atTop (𝓝 (L : EReal)) := by
  set η : ℕ → ℝ := fun i => 2 * (1 / (2 * √(n i)) + |(k i : ℝ) / n i - θ|) / ((k i : ℝ) / n i * (a * (1 - a)))
  have hη : Tendsto η atTop (𝓝 0) := by
    have e1 : Tendsto (fun i => 1 / (2 * √(n i : ℝ))) atTop (𝓝 0) := by
      have : Tendsto (fun i => 2 * √(n i : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hlim)).const_mul_atTop two_pos
      simpa only [one_div] using this.inv_tendsto_atTop
    have e2 : Tendsto (fun i => |(k i : ℝ) / n i - θ|) atTop (𝓝 0) := by simpa using (hρ.sub_const θ).abs
    have h3 := ((e1.add e2).const_mul 2).div (hρ.mul_const (a * (1 - a)))
      (mul_pos hθ.1 (mul_pos h0 (sub_pos.2 h1))).ne'
    rw [add_zero, mul_zero, zero_div] at h3
    exact h3
  have hlt : ∀ᶠ i in atTop, k i < n i := by
    filter_upwards [hρ.eventually (gt_mem_nhds hθ.2), hlim.eventually (eventually_ge_atTop 1)] with i hi hn
    have hn0 : (0 : ℝ) < n i := by exact_mod_cast hn
    rw [div_lt_one hn0] at hi; exact_mod_cast hi
  have t1 : Tendsto (fun i => ((L - η i : ℝ) : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (by simpa using hη.const_sub L)
  have t2 : Tendsto (fun i => ((L + η i : ℝ) : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (by simpa using hη.const_add L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_ <;> filter_upwards [hlt] with i hi
  · obtain ⟨μ, hμ, e⟩ := ratio_eq_Rn (hk i) hi h0 h1
    rw [e, EReal.coe_le_coe_iff]
    have := (abs_le.1 (Rn_near (hk i) hi h0 h1 hθ.1 hμ)).1
    linarith [hL μ hμ]
  · obtain ⟨μ, hμ, e⟩ := hm
    refine (ratio_le_Rn (hk i) hi h0 h1 hμ).trans (EReal.coe_le_coe_iff.2 ?_)
    have := (abs_le.1 (Rn_near (hk i) hi h0 h1 hθ.1 hμ)).2
    linarith

/-! ### The formula for the limit -/

section formula
variable (h0 : 0 < a) (h1 : a < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
include h0 h1 hθ

omit h1 in
/-- The denominator of the fraction in (E-8) is positive on `(0,1]`. -/
theorem phi_den_pos (hx : 0 < x) (hx1 : x ≤ 1) : 0 < a + (1 - a - θ) * x := by
  nlinarith [mul_nonneg h0.le (sub_nonneg.2 hx1), mul_pos (sub_pos.2 hθ.2) hx]

omit h0 in
/-- `1/R` as in (E-8). -/
theorem Rlim_low (hμ : μ ∈ Set.Ioc 0 a) (h : μ ≤ θ) : 0 < (a - μ) * θ + (1 - a) * μ ∧ Rlim θ a μ =
    ((a - μ) * θ + (1 - a) * μ) / ((a - μ) * θ + (1 - a) * μ + (1 - a) * (μ * Real.log (θ / μ))) := by
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hμ.2) hθ.1.le, mul_pos (sub_pos.2 h1) hμ.1], ?_⟩
  unfold Rlim; rw [min_eq_left h, wLim_low hμ.1 h hθ.2.le]; congr 1; ring

theorem le_Rlim {g : ℝ} (hg : 0 ≤ g)
    (H : ∀ μ ∈ Set.Ioc 0 a, μ ≤ θ → (1 - a) * (μ * Real.log (θ / μ)) ≤ g * ((a - μ) * θ + (1 - a) * μ)) :
    ∀ μ ∈ Set.Ioc 0 a, 1 / (1 + g) ≤ Rlim θ a μ := by
  intro μ hμ
  have ha1 := sub_pos.2 h1
  rcases le_or_gt μ θ with h | h
  · obtain ⟨hN, e⟩ := Rlim_low h1 hθ hμ h
    have hl : 0 ≤ Real.log (θ / μ) := Real.log_nonneg ((one_le_div hμ.1).2 h)
    have := H μ hμ h
    have : 0 ≤ (1 - a) * (μ * Real.log (θ / μ)) := mul_nonneg ha1.le (mul_nonneg hμ.1.le hl)
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · obtain ⟨-, w2, w3⟩ := wLim_bounds hμ.1 (hμ.2.trans h1.le) hθ.1
    have hw : 0 < wLim θ μ := (mul_pos hθ.1 hμ.1).trans_le w2
    have hD : 0 < (a - μ) * θ + (1 - a) * wLim θ μ := by nlinarith [mul_nonneg (sub_nonneg.2 hμ.2) hθ.1.le, mul_pos ha1 hw]
    have : 1 ≤ Rlim θ a μ := by
      unfold Rlim; rw [one_le_div hD, min_eq_right h.le]; nlinarith
    exact ((div_le_one (by linarith)).2 (by linarith)).trans this

omit h0 in
theorem Rlim_eq {g : ℝ} (hμ : μ ∈ Set.Ioc 0 a) (h : μ ≤ θ)
    (H : (1 - a) * (μ * Real.log (θ / μ)) = g * ((a - μ) * θ + (1 - a) * μ)) : Rlim θ a μ = 1 / (1 + g) := by
  obtain ⟨hN, e⟩ := Rlim_low h1 hθ hμ h
  rw [e, H]
  have : (a - μ) * θ + (1 - a) * μ + g * ((a - μ) * θ + (1 - a) * μ) = ((a - μ) * θ + (1 - a) * μ) * (1 + g) := by ring
  rw [this, div_mul_eq_div_div, div_self hN.ne']

/-- **The first formula.** If `θ log(θ/a)≥1-a`, the optimal ratio converges to `1/(1+log(θ/a))`. -/
theorem large_limit_low (h : 1 - a ≤ θ * Real.log (θ / a)) (n k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) (hlim : Tendsto n atTop atTop)
    (hρ : Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 θ)) :
    Tendsto (fun i => ratio (univ : Set (Mechanism (n i) (k i) a 1))) atTop (𝓝 ((1 / (1 + Real.log (θ / a)) : ℝ) : EReal)) := by
  have hΛ : 0 < Real.log (θ / a) := by
    by_contra hc; nlinarith [hθ.1]
  have haθ : a < θ := by
    by_contra hc
    exact absurd (Real.log_nonpos (div_pos hθ.1 h0).le ((div_le_one h0).2 (not_lt.1 hc))) (not_le.2 hΛ)
  refine tendsto_of_min h0 h1 hθ (le_Rlim h0 h1 hθ hΛ.le fun μ hμ _ => ?_) ⟨a, ⟨h0, le_rfl⟩, ?_⟩ n k hk hlim hρ
  · have e : Real.log (θ / μ) = Real.log (θ / a) + Real.log (a / μ) := by
      rw [← Real.log_mul (div_pos hθ.1 h0).ne' (div_pos h0 hμ.1).ne']; congr 1; field_simp
    have h3 : μ * Real.log (a / μ) ≤ a - μ := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h0 hμ.1)) hμ.1.le
      refine this.trans (le_of_eq ?_); have := hμ.1.ne'; field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sub_pos.2 h1).le, mul_nonneg (sub_nonneg.2 hμ.2) (sub_nonneg.2 h)]
  · exact Rlim_eq h1 hθ ⟨h0, le_rfl⟩ haθ.le (by ring)

/-- The equation `log(1/x)=1+(1-a-θ)x/a` has exactly one solution in `(0,1)`. -/
theorem existsUnique_root : ∃! x, x ∈ Set.Ioo (0 : ℝ) 1 ∧ Real.log (1 / x) = 1 + (1 - a - θ) * x / a := by
  have hu : ∀ x y : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 → Real.log (1 / x) = 1 + (1 - a - θ) * x / a →
      Real.log (1 / y) = 1 + (1 - a - θ) * y / a → ¬ x < y := fun x y hx hy ex ey hxy => by
    have h3 := Real.log_le_sub_one_of_pos (div_pos hx.1 hy.1)
    have e : Real.log (x / y) = Real.log (1 / y) - Real.log (1 / x) := by
      rw [← Real.log_div (one_div_pos.2 hy.1).ne' (one_div_pos.2 hx.1).ne']; congr 1; have := hx.1.ne'; have := hy.1.ne'; field_simp
    rw [e, ex, ey] at h3
    have h4 := phi_den_pos h0 hθ hy.1 hy.2.le
    have h5 : (1 - a - θ) * (y - x) / a ≤ (x - y) / y := by
      refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
      · ring
      · rw [sub_div, div_self hy.1.ne']
    rw [div_le_div_iff₀ h0 hy.1] at h5
    nlinarith [mul_pos h4 (sub_pos.2 hxy)]
  have hex : ∃ x ∈ Set.Ioo (0 : ℝ) 1, Real.log (1 / x) = 1 + (1 - a - θ) * x / a := by
    set f : ℝ → ℝ := fun x => -Real.log x - 1 - (1 - a - θ) * x / a
    set e := Real.exp (-(1 + 1 / a))
    have he0 : 0 < e := Real.exp_pos _
    have he1 : e < 1 := exp_lt_one_of_neg (by have := one_div_pos.2 h0; linarith)
    have hc : ContinuousOn f (Set.Icc e 1) := by
      refine ((ContinuousOn.neg (Real.continuousOn_log.mono fun z hz => (he0.trans_le hz.1).ne')).sub continuousOn_const).sub ?_
      fun_prop
    have f1 : f 1 < 0 := by
      have : f 1 = (θ - 1) / a := by simp only [f, Real.log_one]; field_simp; ring
      rw [this]; exact div_neg_of_neg_of_pos (by linarith [hθ.2]) h0
    have f0 : 0 < f e := by
      have : f e = (1 - (1 - a - θ) * e) / a := by simp only [f, e, Real.log_exp]; field_simp; ring
      rw [this]; refine div_pos ?_ h0
      nlinarith [mul_pos he0 h0, mul_pos he0 hθ.1]
    obtain ⟨x, hx, h3⟩ := intermediate_value_Ioo' he1.le hc ⟨f1, f0⟩
    refine ⟨x, ⟨he0.trans hx.1, hx.2⟩, ?_⟩
    rw [one_div, Real.log_inv]; simp only [f] at h3; linarith
  obtain ⟨x, hx, e⟩ := hex
  exact ⟨x, ⟨hx, e⟩, fun y hy => le_antisymm (not_lt.1 (hu x y hx hy.1 e hy.2)) (not_lt.1 (hu y x hy.1 hx hy.2 e))⟩

omit h1 in
/-- In the second case the atom `θx` of the worst distribution lies below the floor. -/
theorem root_lt (h : θ * Real.log (θ / a) < 1 - a) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (e : Real.log (1 / x) = 1 + (1 - a - θ) * x / a) :
    θ * x < a := by
  by_contra hc
  rw [not_lt] at hc
  have hθx : 0 < θ * x := mul_pos hθ.1 hx.1
  have e2 : Real.log (1 / x) = Real.log (θ / a) + Real.log (a / (θ * x)) := by
    rw [← Real.log_mul (div_pos hθ.1 h0).ne' (div_pos h0 hθx).ne']; congr 1
    have := hθ.1.ne'; have := hx.1.ne'; field_simp
  have h3 := Real.log_le_sub_one_of_pos (div_pos h0 hθx)
  have h4 := phi_den_pos h0 hθ hx.1 hx.2.le
  have h5 : Real.log (θ / a) < (1 - a) / θ := by rw [lt_div_iff₀ hθ.1]; linarith
  have h6 : 1 + (1 - a - θ) * x / a < (1 - a) / θ + (a / (θ * x) - 1) := by linarith
  have h7 : (1 - a) / θ + (a / (θ * x) - 1) - (1 + (1 - a - θ) * x / a) = -((θ * x - a) * (a + (1 - a - θ) * x)) / (θ * x * a) := by
    have := hθ.1.ne'; have := hx.1.ne'; field_simp; ring
  have h8 : 0 < -((θ * x - a) * (a + (1 - a - θ) * x)) / (θ * x * a) := by rw [← h7]; linarith
  have h9 := (div_pos_iff_of_pos_right (mul_pos hθx h0)).1 h8
  nlinarith [mul_nonneg (sub_nonneg.2 hc) h4.le]

/-- **The second formula.** If `θ log(θ/a)<1-a`, the optimal ratio converges to `a/(a+(1-a)x)`, where `log(1/x)=1+(1-a-θ)x/a`. -/
theorem large_limit_high (h : θ * Real.log (θ / a) < 1 - a) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (e : Real.log (1 / x) = 1 + (1 - a - θ) * x / a) (n k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) (hlim : Tendsto n atTop atTop)
    (hρ : Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 θ)) :
    Tendsto (fun i => ratio (univ : Set (Mechanism (n i) (k i) a 1))) atTop (𝓝 ((a / (a + (1 - a) * x) : ℝ) : EReal)) := by
  have hθx : 0 < θ * x := mul_pos hθ.1 hx.1
  have ha1 := sub_pos.2 h1
  have hg : 0 ≤ (1 - a) * x / a := div_nonneg (mul_nonneg ha1.le hx.1.le) h0.le
  have eL : a / (a + (1 - a) * x) = 1 / (1 + (1 - a) * x / a) := by
    have : 0 < a + (1 - a) * x := by nlinarith [mul_pos ha1 hx.1]
    field_simp
  rw [eL]
  refine tendsto_of_min h0 h1 hθ (le_Rlim h0 h1 hθ hg fun μ hμ hμθ => ?_)
    ⟨θ * x, ⟨hθx, (root_lt h0 hθ h hx e).le⟩, ?_⟩ n k hk hlim hρ
  · have hμ0 := hμ.1
    have e2 : Real.log (θ / μ) = Real.log (1 / x) + Real.log (θ * x / μ) := by
      rw [← Real.log_mul (one_div_pos.2 hx.1).ne' (div_pos hθx hμ0).ne']; congr 1
      have := hx.1.ne'; field_simp
    have h3 : μ * Real.log (θ * x / μ) ≤ θ * x - μ := by
      refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hθx hμ0)) hμ0.le).trans (le_of_eq ?_)
      field_simp
    have e3 : (1 - a) * x / a * ((a - μ) * θ + (1 - a) * μ) = (1 - a) * (θ * x + μ * ((1 - a - θ) * x / a)) := by
      field_simp; ring
    rw [e3]
    refine mul_le_mul_of_nonneg_left ?_ ha1.le
    rw [e2, e]; linarith
  · refine Rlim_eq h1 hθ ⟨hθx, (root_lt h0 hθ h hx e).le⟩ (by nlinarith [hx.2, hθ.1]) ?_
    have : θ / (θ * x) = 1 / x := by have := hθ.1.ne'; have := hx.1.ne'; field_simp
    rw [this, e]; field_simp; ring

/-- Both limits exceed the limit for standard mechanisms. -/
theorem limit_strict : (1 - a ≤ θ * Real.log (θ / a) → 1 / (1 + Real.log (1 / a)) < 1 / (1 + Real.log (θ / a))) ∧
    (θ * Real.log (θ / a) < 1 - a → ∀ x ∈ Set.Ioo (0 : ℝ) 1, Real.log (1 / x) = 1 + (1 - a - θ) * x / a →
      1 / (1 + Real.log (1 / a)) < a / (a + (1 - a) * x)) := by
  have ha1 := sub_pos.2 h1
  constructor
  · intro h
    have hΛ : 0 < Real.log (θ / a) := by by_contra hc; nlinarith [hθ.1]
    exact one_div_lt_one_div_of_lt (by linarith) (by
      have := Real.log_lt_log (div_pos hθ.1 h0) (div_lt_div_of_pos_right hθ.2 h0); linarith)
  · intro h x hx e
    have eL : a / (a + (1 - a) * x) = 1 / (1 + (1 - a) * x / a) := by
      have : 0 < a + (1 - a) * x := by nlinarith [mul_pos ha1 hx.1]
      field_simp
    have hg : 0 ≤ (1 - a) * x / a := div_nonneg (mul_nonneg ha1.le hx.1.le) h0.le
    rw [eL]
    refine one_div_lt_one_div_of_lt (by linarith) ?_
    rcases le_or_gt x a with hxa | hxa
    · have h3 := Real.log_lt_sub_one_of_pos h0 h1.ne
      have h4 : (1 - a) * x / a ≤ 1 - a := by rw [div_le_iff₀ h0]; nlinarith
      rw [one_div, Real.log_inv]; linarith
    · have h3 := root_lt h0 hθ h hx e
      have h4 : θ * x / a < 1 := (div_lt_one h0).2 h3
      have h5 := Real.log_lt_log (one_div_pos.2 hx.1) (one_div_lt_one_div_of_lt h0 hxa)
      have h6 : (1 - a) * x / a = Real.log (1 / x) - 1 + θ * x / a := by rw [e]; ring
      linarith

end formula

/-- **Proposition 7(ii).** If the numbers of units and buyers grow in proportion, `k/n→θ∈(0,1)`, then the optimal ratio converges
to a number strictly above `1/(1+log(1/a))`, the limit for standard mechanisms. -/
theorem proposition7_ii (h0 : 0 < a) (h1 : a < 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ L : ℝ, 1 / (1 + Real.log (1 / a)) < L ∧ L < 1 ∧
      ∀ n k : ℕ → ℕ, (∀ i, 1 ≤ k i) → Tendsto n atTop atTop → Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 θ) →
        Tendsto (fun i => ratio (univ : Set (Mechanism (n i) (k i) a 1))) atTop (𝓝 (L : EReal)) := by
  rcases le_or_gt (1 - a) (θ * Real.log (θ / a)) with h | h
  · have hΛ : 0 < Real.log (θ / a) := by by_contra hc; nlinarith [hθ.1]
    exact ⟨_, (limit_strict h0 h1 hθ).1 h, (div_lt_one (by linarith)).2 (by linarith), large_limit_low h0 h1 hθ h⟩
  · obtain ⟨x, ⟨hx, e⟩, -⟩ := existsUnique_root h0 h1 hθ
    have := mul_pos (sub_pos.2 h1) hx.1
    exact ⟨_, (limit_strict h0 h1 hθ).2 h x hx e, (div_lt_one (by linarith)).2 (by linarith), large_limit_high h0 h1 hθ h hx e⟩

/-- The first formula applies exactly below a cutoff in `(0,θ)`. -/
theorem large_cutoff (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c ∈ Set.Ioo 0 θ, ∀ a ∈ Set.Ioo (0 : ℝ) 1, 1 - a ≤ θ * Real.log (θ / a) ↔ a ≤ c := by
  set G : ℝ → ℝ := fun a => θ * Real.log (θ / a) + a
  have hG : ∀ x y : ℝ, 0 < x → x < y → y ≤ θ → G y < G x := fun x y hx hxy hy => by
    have hy0 := hx.trans hxy
    have h3 := Real.log_lt_sub_one_of_pos (div_pos hx hy0) ((div_lt_one hy0).2 hxy).ne
    have e : Real.log (θ / y) = Real.log (θ / x) + Real.log (x / y) := by
      rw [← Real.log_mul (div_pos hθ.1 hx).ne' (div_pos hx hy0).ne']; congr 1; field_simp
    have h4 : (y - x) / y * y = y - x := div_mul_cancel₀ _ hy0.ne'
    have h5 : x / y - 1 = -((y - x) / y) := by field_simp; ring
    have h6 : 0 < (y - x) / y := div_pos (sub_pos.2 hxy) hy0
    simp only [G]; rw [e]; rw [h5] at h3
    nlinarith [mul_lt_mul_of_pos_left h3 hθ.1]
  set e := θ * Real.exp (-(1 / θ))
  have he0 : 0 < e := mul_pos hθ.1 (Real.exp_pos _)
  have he1 : e < θ := by
    have : Real.exp (-(1 / θ)) < 1 := exp_lt_one_of_neg (by have := one_div_pos.2 hθ.1; linarith)
    simp only [e]; nlinarith [hθ.1]
  have g0 : 1 < G e := by
    have : θ / e = Real.exp (1 / θ) := by simp only [e]; rw [Real.exp_neg]; have := hθ.1.ne'; field_simp
    simp only [G]; rw [this, Real.log_exp, mul_one_div_cancel hθ.1.ne']; linarith
  have g1 : G θ < 1 := by simp only [G]; rw [div_self hθ.1.ne', Real.log_one]; linarith [hθ.2]
  have hc : ContinuousOn G (Set.Icc e θ) := by
    refine ContinuousOn.add (continuousOn_const.mul (ContinuousOn.log (continuousOn_const.div continuousOn_id fun z hz => ?_) fun z hz => ?_)) continuousOn_id
    · exact (he0.trans_le hz.1).ne'
    · exact (div_pos hθ.1 (he0.trans_le hz.1)).ne'
  obtain ⟨c, hc, h3⟩ := intermediate_value_Ioo' he1.le hc ⟨g1, g0⟩
  refine ⟨c, ⟨he0.trans hc.1, hc.2⟩, fun a ha => ?_⟩
  have h4 : 1 - a ≤ θ * Real.log (θ / a) ↔ 1 ≤ G a := by simp only [G]; constructor <;> intro h <;> linarith
  rw [h4]
  constructor
  · intro h
    by_contra hca
    rw [not_le] at hca
    rcases le_or_gt a θ with h5 | h5
    · linarith [hG c a (he0.trans hc.1) hca h5]
    · have : Real.log (θ / a) ≤ 0 := Real.log_nonpos (div_pos hθ.1 ha.1).le ((div_le_one ha.1).2 h5.le)
      simp only [G] at h; nlinarith [hθ.1, ha.2]
  · intro h
    rcases h.eq_or_lt with rfl | h
    · exact h3.ge
    · exact h3 ▸ (hG a c ha.1 h hc.2.le).le

/-- With half as many units as buyers and `a=1/2`, the optimal ratio converges to `e/(1+e)`. -/
theorem large_half (n k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) (hlim : Tendsto n atTop atTop)
    (hρ : Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 (1 / 2))) :
    Tendsto (fun i => ratio (univ : Set (Mechanism (n i) (k i) (1 / 2) 1))) atTop
      (𝓝 ((Real.exp 1 / (1 + Real.exp 1) : ℝ) : EReal)) := by
  have he := Real.exp_pos 1
  have h := large_limit_high (a := 1 / 2) (θ := 1 / 2) (x := (Real.exp 1)⁻¹) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    (by norm_num) ⟨inv_pos.2 he, inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.2 one_pos)⟩
    (by rw [one_div, inv_inv, Real.log_exp]; norm_num) n k hk hlim hρ
  convert h using 3
  field_simp; ring

/-- The numbers after Proposition 7: the limits are 73.1% and 59.1% for `k/n→1/2` and `a=1/2`, and 47.7% and 41.9% for `k/n→3/4` and
`a=1/4`, where the first formula applies and equals the ratio for a single buyer with floor `1/3`. -/
theorem large_numbers :
    |Real.exp 1 / (1 + Real.exp 1) - 0.731| < 0.0005 ∧ |1 / (1 + Real.log (1 / (1 / 2))) - 0.591| < 0.0005 ∧
    (1 - 1 / 4 : ℝ) ≤ 3 / 4 * Real.log (3 / 4 / (1 / 4)) ∧
    |1 / (1 + Real.log (3 / 4 / (1 / 4))) - 0.477| < 0.0005 ∧ |1 / (1 + Real.log (1 / (1 / 4))) - 0.419| < 0.0005 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have l2 : (0.6931 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6932 := ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  have l3 : (1.0986 : ℝ) ≤ -Real.log (1 / 3) ∧ -Real.log (1 / 3) ≤ 1.09862 :=
    nlog_enclose 1 8 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h2 : Real.log (1 / (1 / 2)) = Real.log 2 := by norm_num
  have h3 : Real.log (3 / 4 / (1 / 4)) = -Real.log (1 / 3) := by rw [← Real.log_inv]; norm_num
  have h4 : Real.log (1 / (1 / 4)) = 2 * Real.log 2 := by
    rw [show (1 / (1 / 4) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h2, h3, h4]
  have key : ∀ u v c : ℝ, 0 < v → (c - 0.0005) * v < u → u < (c + 0.0005) * v → |u / v - c| < 0.0005 := fun u v c hv a b => by
    rw [abs_lt]; constructor
    · have := (lt_div_iff₀ hv).2 a; linarith
    · have := (div_lt_iff₀ hv).2 b; linarith
  refine ⟨key _ _ _ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_, ?_, key _ _ _ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_⟩ <;> linarith [l2.1, l2.2, l3.1, l3.2]

/-- The first formula is the ratio for one buyer whose value is at least `a/θ`. -/
theorem large_single_buyer (h0 : 0 < a) (haθ : a < θ) :
    ratio (univ : Set (Mechanism 1 1 (a / θ) 1)) = ((1 / (1 + Real.log (θ / a)) : ℝ) : EReal) := by
  have hθ := h0.trans haθ
  rw [(ratios_full le_rfl (div_pos h0 hθ) ((div_lt_one hθ).2 haθ)).1, sub_eq_add_neg, ← Real.log_inv, inv_div]

end RMUA
