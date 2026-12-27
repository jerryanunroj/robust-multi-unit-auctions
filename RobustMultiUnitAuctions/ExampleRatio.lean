import RobustMultiUnitAuctions.ExampleRegret
import RobustMultiUnitAuctions.RatioDirect

/-!
# Two units and three buyers: the ratio objective

The cutoffs `τ≃0.2119`, `τ₀≃0.6749`, `τₛ≃0.6991`, the ratios of all classes on `[0.3,1]`, and the comparison of the two
sources of gains discussed in an earlier version of the paper.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

private theorem h12 : 1 ≤ 2 := by norm_num
private theorem h23 : 2 < 3 := by norm_num

private theorem lt_mul_div {x a b c : ℝ} (hc : 0 < c) : x < a * (b / c) ↔ x * c < a * b := by
  rw [← mul_div_assoc, lt_div_iff₀ hc]
private theorem mul_div_lt {x a b c : ℝ} (hc : 0 < c) : a * (b / c) < x ↔ a * b < x * c := by
  rw [← mul_div_assoc, div_lt_iff₀ hc]
private theorem lt_div_mul {x a b c : ℝ} (hc : 0 < c) : x < b / c * a ↔ x * c < b * a := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hc]
private theorem div_mul_lt {x a b c : ℝ} (hc : 0 < c) : b / c * a < x ↔ b * a < x * c := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc]

/-- The no-reserve ratio in terms of `p=π₀(α)`: `α=2p²/(1-p²)` and `2a(3p²-1)+4(1-a)p³=0`. -/
theorem noReserve32 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : ∃ α ∈ Set.Ioo (0 : ℝ) 1,
    ratio (noReserve 3 2 a 1) = ((α : ℝ) : EReal) ∧ ratio (detReserve 3 2 a 1) = ((α : ℝ) : EReal) ∧
    pZero 3 2 α ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * pZero 3 2 α ^ 2 = α * (1 - pZero 3 2 α ^ 2) ∧
    2 * a * (3 * pZero 3 2 α ^ 2 - 1) + 4 * (1 - a) * pZero 3 2 α ^ 3 = 0 := by
  obtain ⟨α, hα, h1, h2, -, -, -, -, ⟨h3, -⟩, -⟩ := ratio_floor (n := 3) (k := 2) h12 h23 ha0 ha1
  obtain ⟨p1, p2⟩ := pZero32 hα.1
  refine ⟨α, hα, h1, h2, p1, p2, ?_⟩
  rw [A32, C32] at h3
  push_cast at h3
  set p := pZero 3 2 α
  linear_combination (-(1 - p ^ 2)) * h3 + (2 * a + (1 - a) * (3 * p - p ^ 3)) * p2

/-! ### The cutoffs of Proposition 6 -/

/-- **The cutoffs of Proposition 6 for three buyers and two units**: `τ₀≃0.6749` and `τₛ≃0.6991`. -/
theorem proposition6_cutoffs32 : ∃ τ₀ τₛ : ℝ, |τ₀ - 0.6749| < 0.00005 ∧ |τₛ - 0.6991| < 0.00005 ∧
    ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (ratio (randReserve 3 2 a 1) = ratio (noReserve 3 2 a 1) ↔ τ₀ ≤ a) ∧
      (ratio (standard 3 2 a 1) = ratio (noReserve 3 2 a 1) ↔ τₛ ≤ a) ∧
      (ratio (randReserve 3 2 a 1) < ratio (standard 3 2 a 1) ↔ a < τₛ) := by
  obtain ⟨τ₀, τₛ, t0, t1, t2, hall, -, h2⟩ := proposition6 (n := 3) (k := 2) h12 h23
  refine ⟨τ₀, τₛ, ?_, ?_, fun a ha => ?_⟩
  · have hm : τ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨t0, t1.trans_lt t2⟩
    obtain ⟨α, hα, r1, -, e1, -⟩ := hall τ₀ hm
    obtain ⟨α', -, r2, -, p1, -, p3⟩ := noReserve32 hm.1 hm.2
    have hαα : α = α' := by rw [r1] at r2; exact_mod_cast r2
    subst hαα
    have h0 := e1.2 rfl
    unfold aZero at h0
    rw [gg32 p1.1.le p1.2] at h0
    set p := pZero 3 2 α
    have hp := p1.1
    have hq : 0 < 2 * (1 + p + p ^ 2) := by positivity
    have h3 : τ₀ * (2 * (1 + p + p ^ 2)) = 3 * p * (1 + p) := by rw [h0]; field_simp
    have hf : -2 * p ^ 4 + 7 * p ^ 3 + 13 * p ^ 2 - 3 * p - 3 = 0 := by
      have : 2 * p * (-2 * p ^ 4 + 7 * p ^ 3 + 13 * p ^ 2 - 3 * p - 3) = 0 := by
        linear_combination (2 * (1 + p + p ^ 2)) * p3 - (2 * (3 * p ^ 2 - 1) - 4 * p ^ 3) * h3
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have loc : ∀ a : ℝ, 0.5 < a → a < 1 → 0 < -2 * (p ^ 3 + p ^ 2 * a + p * a ^ 2 + a ^ 3) +
        7 * (p ^ 2 + p * a + a ^ 2) + 13 * (p + a) - 3 := fun a ha ha1 => by
      have hp1 := p1.2
      have a0 : 0 < a := by linarith
      have : p ^ 3 ≤ p ^ 2 := by nlinarith [mul_pos hp hp]
      have : p ^ 2 * a ≤ p ^ 2 := by nlinarith [mul_pos hp hp]
      have : p * a ^ 2 ≤ p * a := by nlinarith [mul_pos hp a0]
      have : a ^ 3 ≤ a ^ 2 := by nlinarith [mul_pos a0 a0]
      nlinarith [mul_pos hp a0, mul_pos hp hp, mul_pos a0 a0]
    have b1 : 0.53345 < p := by
      have h := loc 0.53345 (by norm_num) (by norm_num)
      have e : (p - 0.53345) * (-2 * (p ^ 3 + p ^ 2 * 0.53345 + p * 0.53345 ^ 2 + 0.53345 ^ 3) +
        7 * (p ^ 2 + p * 0.53345 + 0.53345 ^ 2) + 13 * (p + 0.53345) - 3) =
        -(-2 * 0.53345 ^ 4 + 7 * 0.53345 ^ 3 + 13 * 0.53345 ^ 2 - 3 * 0.53345 - 3) := by linear_combination hf
      have : 0 < p - 0.53345 := pos_of_mul_pos_left (by rw [e]; norm_num) h.le
      linarith
    have b2 : p < 0.53348 := by
      have h := loc 0.53348 (by norm_num) (by norm_num)
      have e : (0.53348 - p) * (-2 * (p ^ 3 + p ^ 2 * 0.53348 + p * 0.53348 ^ 2 + 0.53348 ^ 3) +
        7 * (p ^ 2 + p * 0.53348 + 0.53348 ^ 2) + 13 * (p + 0.53348) - 3) =
        (-2 * 0.53348 ^ 4 + 7 * 0.53348 ^ 3 + 13 * 0.53348 ^ 2 - 3 * 0.53348 - 3) := by linear_combination -hf
      have : 0 < 0.53348 - p := pos_of_mul_pos_left (by rw [e]; norm_num) h.le
      linarith
    have e : τ₀ = 3 * p * (1 + p) / (2 * (1 + p + p ^ 2)) := by rw [eq_div_iff hq.ne']; exact h3
    rw [e, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hq]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hq]; nlinarith
  · have hm : τₛ ∈ Set.Ioo (0 : ℝ) 1 := ⟨t0.trans_le t1, t2⟩
    obtain ⟨α, hα, r1, -, -, e1, -⟩ := hall τₛ hm
    obtain ⟨α', -, r2, -, p1, -, p3⟩ := noReserve32 hm.1 hm.2
    have hαα : α = α' := by rw [r1] at r2; exact_mod_cast r2
    subst hαα
    have h0 := e1.2 rfl
    unfold aS at h0
    rw [show (2 : ℕ) - 1 = 1 from rfl, gj32] at h0
    set p := pZero 3 2 α
    have hp := p1.1
    have hq : 0 < 1 + p := by linarith
    have h3 : τₛ * (1 + p) = 2 * p := by rw [h0]; field_simp
    have hf : 4 * p ^ 2 - p ^ 3 - 1 = 0 := by
      have : 4 * p * (4 * p ^ 2 - p ^ 3 - 1) = 0 := by
        linear_combination (1 + p) * p3 - (2 * (3 * p ^ 2 - 1) - 4 * p ^ 3) * h3
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have loc : ∀ a : ℝ, 0 < a → a < 1 → 0 < 4 * (p + a) - (p ^ 2 + p * a + a ^ 2) := fun a ha ha1 => by
      have hp1 := p1.2
      nlinarith [mul_pos hp ha]
    have b1 : 0.53739 < p := by
      have h := loc 0.53739 (by norm_num) (by norm_num)
      have e : (p - 0.53739) * (4 * (p + 0.53739) - (p ^ 2 + p * 0.53739 + 0.53739 ^ 2)) =
        -(4 * 0.53739 ^ 2 - 0.53739 ^ 3 - 1) := by linear_combination hf
      have : 0 < p - 0.53739 := pos_of_mul_pos_left (by rw [e]; norm_num) h.le
      linarith
    have b2 : p < 0.53742 := by
      have h := loc 0.53742 (by norm_num) (by norm_num)
      have e : (0.53742 - p) * (4 * (p + 0.53742) - (p ^ 2 + p * 0.53742 + 0.53742 ^ 2)) =
        (4 * 0.53742 ^ 2 - 0.53742 ^ 3 - 1) := by linear_combination -hf
      have : 0 < 0.53742 - p := pos_of_mul_pos_left (by rw [e]; norm_num) h.le
      linarith
    have e : τₛ = 2 * p / (1 + p) := by rw [eq_div_iff hq.ne']; exact h3
    rw [e, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hq]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hq]; linarith
  · obtain ⟨_, -, -, -, -, -, c1, c2⟩ := hall a ha
    exact ⟨c1, c2, (h2 (by norm_num)).2 a ha⟩

/-! ### The cutoff of Theorem 6 -/

theorem contOn_HP32 {u v : ℝ} (hu : 0 < u) (hv : v < 1) : ContinuousOn (HP 3 2) (Set.Icc u v) := fun q hq =>
  (hasDerivAt_HP h12 h23 (hu.trans_le hq.1) (hq.2.trans_lt hv)).continuousAt.continuousWithinAt

theorem contOn_W32 {u v : ℝ} (hu : 0 < u) : ContinuousOn (W 3 2) (Set.Icc u v) := by
  unfold W
  exact continuous_A.continuousOn.add ((continuous_const.mul continuous_id).continuousOn.mul
    (continuousOn_I.mono fun q hq => hu.trans_le hq.1))

theorem W32 {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    W 3 2 q = 3 * q - q ^ 3 + 3 * q * (-Real.log q - (1 - q ^ 2) / 2) := by
  unfold W; rw [A32, I32 h0 h1]; norm_num

theorem W32_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < W 3 2 q := by
  have h2 := I_pos (n := 3) h12 h0 h1
  unfold W; rw [A32]
  have : 0 < 3 * q - q ^ 3 := by nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
  have : 0 < ((3 : ℕ) : ℝ) * q * I 3 2 q := by positivity
  linarith

/-- The unique crossing `τ` of Theorem 6 lies within `0.00005` of `0.2119`. -/
theorem tau32 {τ : ℝ} (hu : ∀ q ∈ Set.Ioo (0 : ℝ) 1, alphaZero 3 2 q = LamP 3 2 q → q = τ) :
    |τ - 0.2119| < 0.00005 := by
  have hc : ContinuousOn (fun q => W 3 2 q - A 3 2 q * HP 3 2 q) (Set.Icc (4237 / 20000) (4239 / 20000)) :=
    (contOn_W32 (by norm_num)).sub (continuous_A.continuousOn.mul (contOn_HP32 (by norm_num) (by norm_num)))
  have s1 : W 3 2 (4237 / 20000) - A 3 2 (4237 / 20000) * HP 3 2 (4237 / 20000) < 0 := by
    rw [W32 (by norm_num) (by norm_num), A32, HP32 (by norm_num) (by norm_num), sub_neg,
      lt_mul_div (by norm_num)]
    norm_num; linarith [ln_tau1.1, ln_tau1.2]
  have s2 : 0 < W 3 2 (4239 / 20000) - A 3 2 (4239 / 20000) * HP 3 2 (4239 / 20000) := by
    rw [W32 (by norm_num) (by norm_num), A32, HP32 (by norm_num) (by norm_num), sub_pos,
      mul_div_lt (by norm_num)]
    norm_num; linarith [ln_tau2.1, ln_tau2.2]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (by norm_num) hc ⟨s1, s2⟩
  have hz1 : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h1 : z = τ := hu z hz1 (by
    unfold alphaZero LamP
    rw [div_eq_div_iff (W32_pos hz1.1 hz1.2).ne' (HP_pos h12 h23 hz1).ne']
    beta_reduce at hz0; linarith)
  rw [← h1, abs_lt]; constructor <;> linarith [hz.1, hz.2]

/-- The root of (E-2) at `a=0.3` and the ratio `0.56038`. -/
theorem alphaPool32 {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (3 / 10))
    (hu : ∀ y ∈ Set.Ioo (0 : ℝ) (3 / 10), AlphaPool 3 2 (3 / 10) y → y = x) : |LamP 3 2 x - 0.56038| < 0.000005 := by
  have hc : ContinuousOn (fun q => ((3 / 10 - q) * 2 + 7 / 10 * W 3 2 q) - HP 3 2 q * ((3 / 10 - q) * 2 + 7 / 10 * A 3 2 q))
      (Set.Icc (247131 / 1000000) (247133 / 1000000)) := by
    refine ContinuousOn.sub (ContinuousOn.add (by fun_prop) (continuousOn_const.mul (contOn_W32 (by norm_num)))) ?_
    exact (contOn_HP32 (by norm_num) (by norm_num)).mul
      (ContinuousOn.add (by fun_prop) (continuousOn_const.mul continuous_A.continuousOn))
  have s1 : ((3 / 10 - 247131 / 1000000) * 2 + 7 / 10 * W 3 2 (247131 / 1000000)) -
      HP 3 2 (247131 / 1000000) * ((3 / 10 - 247131 / 1000000) * 2 + 7 / 10 * A 3 2 (247131 / 1000000)) < 0 := by
    rw [W32 (by norm_num) (by norm_num), A32, HP32 (by norm_num) (by norm_num), sub_neg,
      lt_div_mul (by norm_num)]
    norm_num; linarith [ln_x1.1, ln_x1.2]
  have s2 : 0 < ((3 / 10 - 247133 / 1000000) * 2 + 7 / 10 * W 3 2 (247133 / 1000000)) -
      HP 3 2 (247133 / 1000000) * ((3 / 10 - 247133 / 1000000) * 2 + 7 / 10 * A 3 2 (247133 / 1000000)) := by
    rw [W32 (by norm_num) (by norm_num), A32, HP32 (by norm_num) (by norm_num), sub_pos,
      div_mul_lt (by norm_num)]
    norm_num; linarith [ln_x2.1, ln_x2.2]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (by norm_num) hc ⟨s1, s2⟩
  beta_reduce at hz0
  have hz1 : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz3 : z ∈ Set.Ioo (0 : ℝ) (3 / 10) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hHP := HP_pos (n := 3) (k := 2) h12 h23 hz1
  have h1 : z = x := hu z hz3 (by
    unfold AlphaPool LamP
    have e0 : 1 - z ≠ 0 := by linarith [hz1.2]
    have e1 : (3 / 10 - z) / (1 - z) * ((2 : ℕ) : ℝ) + (1 - (3 / 10 - z) / (1 - z)) * A 3 2 z =
      ((3 / 10 - z) * 2 + 7 / 10 * A 3 2 z) / (1 - z) := by field_simp; push_cast; ring
    have e2 : (3 / 10 - z) / (1 - z) * ((2 : ℕ) : ℝ) + (1 - (3 / 10 - z) / (1 - z)) * W 3 2 z =
      ((3 / 10 - z) * 2 + 7 / 10 * W 3 2 z) / (1 - z) := by field_simp; push_cast; ring
    have hW : 0 < (3 / 10 - z) * 2 + 7 / 10 * W 3 2 z := by linarith [W32_pos hz1.1 hz1.2, hz3.2]
    rw [e1, e2, div_div_div_cancel_right₀ e0, div_eq_div_iff hHP.ne' hW.ne']
    linarith)
  rw [← h1]
  have hm := HP_strictAntiOn (n := 3) (k := 2) h12 h23
  have g1 := hm (by constructor <;> norm_num) hz1 hz.1
  have g2 := hm hz1 (by constructor <;> norm_num) hz.2
  rw [HP32 (q := 247131 / 1000000) (by norm_num) (by norm_num), lt_div_iff₀ (by norm_num)] at g1
  rw [HP32 (q := 247133 / 1000000) (by norm_num) (by norm_num), div_lt_iff₀ (by norm_num)] at g2
  norm_num at g1 g2
  unfold LamP
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hHP]; linarith [ln_x1.2]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hHP]; linarith [ln_x2.1]

/-! ### Randomized reserves -/

theorem gg_mul_lt {a p : ℝ} (h0 : 0 < p) (h1 : p < 1) : a * gg 3 2 p < p ↔ a * (2 * (1 + p + p ^ 2)) < p * (3 * (1 + p)) := by
  rw [gg32 h0.le h1, ← mul_div_assoc, div_lt_iff₀ (by positivity)]

/-- Two test points enclose `α_rand`. -/
theorem rand_bracket {a p₁ p₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hτ : ratio (randReserve 3 2 a 1) ≠ ratio (noReserve 3 2 a 1))
    (h1 : p₁ ∈ Set.Ioo (0 : ℝ) 1) (h2 : p₂ ∈ Set.Ioo (0 : ℝ) 1)
    (y1 : a * gg 3 2 p₁ < p₁) (y2 : a * gg 3 2 p₂ < p₂)
    (s1 : 1 / Hcap 3 2 (a * gg 3 2 p₁) p₁ < A 3 2 (a * gg 3 2 p₁) / Wd 3 2 a (a * gg 3 2 p₁) p₁)
    (s2 : A 3 2 (a * gg 3 2 p₂) / Wd 3 2 a (a * gg 3 2 p₂) p₂ < 1 / Hcap 3 2 (a * gg 3 2 p₂) p₂) :
    ∃ α : ℝ, ratio (randReserve 3 2 a 1) = ((α : ℝ) : EReal) ∧
      1 / Hcap 3 2 (a * gg 3 2 p₁) p₁ < α ∧ α < 1 / Hcap 3 2 (a * gg 3 2 p₂) p₂ := by
  obtain ⟨p, hp, hy, he, hr, hall⟩ := ratio_direct (n := 3) (k := 2) h12 h23 ha0 ha1 hτ
  have k1 : p₁ < p := by
    obtain ⟨-, -, c⟩ := hall p₁ h1 y1
    rcases lt_trichotomy p₁ p with h | h | h
    · exact h
    · rw [h] at s1; exact absurd he s1.ne
    · exact absurd (c h) (not_lt.2 s1.le)
  have k2 : p < p₂ := by
    obtain ⟨-, c, -⟩ := hall p₂ h2 y2
    rcases lt_trichotomy p₂ p with h | h | h
    · exact absurd (c h) (not_lt.2 s2.le)
    · rw [h] at s2; exact absurd he s2.ne'
    · exact h
  have m1 := mid_strictAnti (n := 3) (k := 2) h12 h23 ha0 ha1 h1.1 k1 hp.2.le
  have m2 := mid_strictAnti (n := 3) (k := 2) h12 h23 ha0 ha1 hp.1 k2 h2.2.le
  have q1 := Hcap_pos (n := 3) (k := 2) h12 h23 (dgg_mem h12 h23 ha0 ha1 hp.1 hp.2.le).1 hy hp.2.le
  have q2 := Hcap_pos (n := 3) (k := 2) h12 h23 (dgg_mem h12 h23 ha0 ha1 h2.1 h2.2.le).1 y2 h2.2.le
  exact ⟨_, hr, one_div_lt_one_div_of_lt q1 m1, one_div_lt_one_div_of_lt q2 m2⟩

/-- Closed forms used in `rand_bracket`. -/
theorem Wd32 {a y p : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) (h2 : 0 < p) (h3 : p ≤ 1) : Wd 3 2 a y p =
    3 * y - y ^ 3 + 3 * a * (2 / 3 - p + p ^ 3 / 3) +
      3 * y * ((-Real.log y - (1 - y ^ 2) / 2) - (-Real.log p - (1 - p ^ 2) / 2)) := by
  unfold Wd; rw [A32, L32, I32 h0 h1, I32 h2 h3]; norm_num

theorem rand_ne {a : ℝ} (ha0 : 0 < a) (ha : a < 0.67) :
    ratio (randReserve 3 2 a 1) ≠ ratio (noReserve 3 2 a 1) := fun h => by
  obtain ⟨τ₀, τₛ, h1, -, h3⟩ := proposition6_cutoffs32
  have := (h3 a ⟨ha0, by linarith⟩).1.1 h
  linarith [(abs_lt.1 h1).1]

theorem yr1_eq : (3 / 10 : ℝ) * gg 3 2 (30733 / 62500) = 6771579789 / 29135312500 := by
  rw [gg32 (by norm_num) (by norm_num)]; norm_num
theorem yr2_eq : (3 / 10 : ℝ) * gg 3 2 (491729 / 1000000) = 1733526409441 / 7458645000000 := by
  rw [gg32 (by norm_num) (by norm_num)]; norm_num
theorem yl1_eq : (1 / 100 : ℝ) * gg 3 2 (9 / 20) = 661 / 87000 := by
  rw [gg32 (by norm_num) (by norm_num)]; norm_num
theorem yl2_eq : (1 / 100 : ℝ) * gg 3 2 (1 / 2) = 7 / 900 := by
  rw [gg32 (by norm_num) (by norm_num)]; norm_num

/-- `α_rand ≃ 0.51294` at `a=0.3`. -/
theorem rand32 : ∃ α : ℝ, ratio (randReserve 3 2 (3 / 10) 1) = ((α : ℝ) : EReal) ∧ |α - 0.51294| < 0.000005 := by
  have hW1 : 0 < Wd 3 2 (3 / 10) (6771579789 / 29135312500) (30733 / 62500) := by
    rw [Wd32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num; linarith [ln_yr1.1, ln_pr1.2]
  have hW2 : 0 < Wd 3 2 (3 / 10) (1733526409441 / 7458645000000) (491729 / 1000000) := by
    rw [Wd32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num; linarith [ln_yr2.1, ln_pr2.2]
  have hH1 : 0 < Hcap 3 2 (6771579789 / 29135312500) (30733 / 62500) := by
    rw [Hcap32 (by norm_num) (by norm_num) (by norm_num)]
    refine div_pos ?_ (by norm_num)
    norm_num; linarith [ln_yr1.1, ln_pr1.2]
  have hH2 : 0 < Hcap 3 2 (1733526409441 / 7458645000000) (491729 / 1000000) := by
    rw [Hcap32 (by norm_num) (by norm_num) (by norm_num)]
    refine div_pos ?_ (by norm_num)
    norm_num; linarith [ln_yr2.1, ln_pr2.2]
  obtain ⟨α, hα, a1, a2⟩ := rand_bracket (a := 3 / 10) (p₁ := 30733 / 62500) (p₂ := 491729 / 1000000) (by norm_num) (by norm_num)
    (rand_ne (by norm_num) (by norm_num)) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by rw [yr1_eq]; norm_num) (by rw [yr2_eq]; norm_num)
    (by
      rw [yr1_eq, div_lt_div_iff₀ hH1 hW1, one_mul, A32, Wd32 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        Hcap32 (by norm_num) (by norm_num) (by norm_num), lt_mul_div (by norm_num)]
      norm_num; linarith [ln_yr1.1, ln_yr1.2, ln_pr1.1, ln_pr1.2])
    (by
      rw [yr2_eq, div_lt_div_iff₀ hW2 hH2, one_mul, A32, Wd32 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        Hcap32 (by norm_num) (by norm_num) (by norm_num), mul_div_lt (by norm_num)]
      norm_num; linarith [ln_yr2.1, ln_yr2.2, ln_pr2.1, ln_pr2.2])
  refine ⟨α, hα, ?_⟩
  rw [yr1_eq] at a1
  rw [yr2_eq] at a2
  have b2 : 1 / Hcap 3 2 (1733526409441 / 7458645000000) (491729 / 1000000) < (0.512939 : ℝ) := by
    rw [div_lt_iff₀ hH2, Hcap32 (by norm_num) (by norm_num) (by norm_num), ← mul_div_assoc, one_lt_div (by norm_num)]
    norm_num; linarith [ln_yr2.1, ln_pr2.2]
  have b1' : (0.5129351 : ℝ) < 1 / Hcap 3 2 (6771579789 / 29135312500) (30733 / 62500) := by
    rw [lt_div_iff₀ hH1, Hcap32 (by norm_num) (by norm_num) (by norm_num), ← mul_div_assoc, div_lt_one (by norm_num)]
    norm_num; linarith [ln_yr1.2, ln_pr1.1]
  rw [abs_lt]; constructor <;> linarith

/-- `α_det=α_a ≃ 0.49115` at `a=0.3`. -/
theorem det32 : ∃ α : ℝ, ratio (noReserve 3 2 (3 / 10) 1) = ((α : ℝ) : EReal) ∧
    ratio (detReserve 3 2 (3 / 10) 1) = ((α : ℝ) : EReal) ∧ |α - 0.49115| < 0.000005 := by
  obtain ⟨α, hα, h1, h2, p1, p2, p3⟩ := noReserve32 (a := 3 / 10) (by norm_num) (by norm_num)
  refine ⟨α, h1, h2, ?_⟩
  set p := pZero 3 2 α
  have hp := p1.1
  have b1 : 0.444023 < p := by
    by_contra hc
    push Not at hc
    have c1 := pow_le_pow_left₀ hp.le hc 2
    have c2 := pow_le_pow_left₀ hp.le hc 3
    norm_num at c1 c2; linarith
  have b2 : p < 0.444024 := by
    by_contra hc
    push Not at hc
    have c1 := pow_le_pow_left₀ (by norm_num) hc 2
    have c2 := pow_le_pow_left₀ (by norm_num) hc 3
    norm_num at c1 c2; linarith
  have c1 := pow_lt_pow_left₀ b1 (by norm_num) (two_ne_zero)
  have c2 := pow_lt_pow_left₀ b2 hp.le (two_ne_zero)
  norm_num at c1 c2
  have hq : 0 < 1 - p ^ 2 := by linarith
  have e : α = 2 * p ^ 2 / (1 - p ^ 2) := by rw [eq_div_iff hq.ne']; exact p2.symm
  rw [e, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hq]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hq]; linarith

/-- **Two units and three buyers, ratios** (`n=3`, `k=2`, `[0.3,1]`), with `τ≃0.2119`. The ratio auction only pools, and the
best standard mechanism lies strictly between the last two rows. -/
theorem three_two_ratio :
    (∃ v : ℝ, ratio (noReserve 3 2 (3 / 10) 1) = ((v : ℝ) : EReal) ∧ |v - 0.49115| < 0.000005) ∧
    (∃ v : ℝ, ratio (detReserve 3 2 (3 / 10) 1) = ((v : ℝ) : EReal) ∧ |v - 0.49115| < 0.000005) ∧
    (∃ v : ℝ, ratio (randReserve 3 2 (3 / 10) 1) = ((v : ℝ) : EReal) ∧ |v - 0.51294| < 0.000005) ∧
    (∃ τ : ℝ, |τ - 0.2119| < 0.00005 ∧ (alphaZero 3 2 τ = LamP 3 2 τ ∧
        ∀ q ∈ Set.Ioo (0 : ℝ) 1, alphaZero 3 2 q = LamP 3 2 q → q = τ) ∧
      ∃ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1), ratio (univ : Set (Mechanism 3 2 (3 / 10) 1)) = ((α : ℝ) : EReal) ∧
        |α - 0.56038| < 0.000005 ∧
        ∀ {S : Set ℝ} (hS : FormatRule 3 2 α (xOpt 3 2 α (3 / 10)) (cOpt 3 2 α (3 / 10)) S),
          (thrLottery (thrHyp_opt (a := 3 / 10) h12 h23 hα.1 (by norm_num)) hS).KV = 0) ∧
    ratio (randReserve 3 2 (3 / 10) 1) < ratio (standard 3 2 (3 / 10) 1) ∧
    ratio (standard 3 2 (3 / 10) 1) < ratio (univ : Set (Mechanism 3 2 (3 / 10) 1)) := by
  obtain ⟨α, d1, d2, d3⟩ := det32
  obtain ⟨τ, hτ, t1, t2, t3⟩ := theorem6 (n := 3) (k := 2) h12 h23
  have ht := tau32 t2
  have ht3 : τ < 3 / 10 := by linarith [(abs_lt.1 ht).2]
  obtain ⟨β, hβ, r1, -, -, r2, -, r3, r4, -⟩ := t3 (3 / 10) (by norm_num) (by norm_num)
  obtain ⟨x, hx, -, hx2, hx3⟩ := r2 ht3
  obtain ⟨τ₀, τₛ, -, hs, hc⟩ := proposition6_cutoffs32
  refine ⟨⟨α, d1, d3⟩, ⟨α, d2, d3⟩, rand32, ⟨τ, ht, ⟨t1, t2⟩, β, hβ, r1, ?_, fun hS => (r3 hS).2.2.2.2.2.2 ht3.le⟩, ?_, ?_⟩
  · rw [hx3]; exact alphaPool32 hx hx2
  · exact (hc (3 / 10) (by constructor <;> norm_num)).2.2.2 (by linarith [(abs_lt.1 hs).1])
  · rw [r1]; exact r4

/-! ### The sources of the gains (from an earlier version of the paper) -/

/-- **Low floors, ratio.** At `a=0.01`, the left end of the ratio panel, randomizing the reserve raises the ratio from
`2/35` to more than `0.18`, while going beyond common reserves adds less than `0.016`. -/
theorem three_two_gains_ratio_low : ∃ αd αr α : ℝ,
    ratio (detReserve 3 2 (1 / 100) 1) = ((αd : ℝ) : EReal) ∧ ratio (randReserve 3 2 (1 / 100) 1) = ((αr : ℝ) : EReal) ∧
    ratio (univ : Set (Mechanism 3 2 (1 / 100) 1)) = ((α : ℝ) : EReal) ∧ αd = 2 / 35 ∧ 0.18 < αr ∧ α < 0.196 ∧
    α - αr < αr - αd := by
  have hdet : ratio (detReserve 3 2 (1 / 100) 1) = ((2 / 35 : ℝ) : EReal) := by
    obtain ⟨α, hα, h1, h2, p1, p2, p3⟩ := noReserve32 (a := 1 / 100) (by norm_num) (by norm_num)
    rw [h2]
    set p := pZero 3 2 α
    have hp := p1.1
    have h3 : (p - 1 / 6) * (198 * p ^ 2 + 36 * p + 6) = 0 := by linear_combination 50 * p3
    have hp6 : p = 1 / 6 := by
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · nlinarith [mul_pos hp hp]
    rw [hp6] at p2
    have : α = 2 / 35 := by norm_num at p2; linarith
    rw [this]
  have hW1 : 0 < Wd 3 2 (1 / 100) (661 / 87000) (9 / 20) := by
    rw [Wd32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num; linarith [ln_yl1.1, ln_pl1.2]
  have hW2 : 0 < Wd 3 2 (1 / 100) (7 / 900) (1 / 2) := by
    rw [Wd32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num; linarith [ln_yl2.1, ln_pl2.2]
  have hH1 : 0 < Hcap 3 2 (661 / 87000) (9 / 20) := by
    rw [Hcap32 (by norm_num) (by norm_num) (by norm_num)]
    refine div_pos ?_ (by norm_num)
    norm_num; linarith [ln_yl1.1, ln_pl1.2]
  have hH2 : 0 < Hcap 3 2 (7 / 900) (1 / 2) := by
    rw [Hcap32 (by norm_num) (by norm_num) (by norm_num)]
    refine div_pos ?_ (by norm_num)
    norm_num; linarith [ln_yl2.1, ln_pl2.2]
  obtain ⟨αr, hαr, a1, -⟩ := rand_bracket (a := 1 / 100) (p₁ := 9 / 20) (p₂ := 1 / 2) (by norm_num) (by norm_num)
    (rand_ne (by norm_num) (by norm_num)) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by rw [yl1_eq]; norm_num) (by rw [yl2_eq]; norm_num)
    (by
      rw [yl1_eq, div_lt_div_iff₀ hH1 hW1, one_mul, A32, Wd32 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        Hcap32 (by norm_num) (by norm_num) (by norm_num), lt_mul_div (by norm_num)]
      norm_num; linarith [ln_yl1.1, ln_yl1.2, ln_pl1.1, ln_pl1.2])
    (by
      rw [yl2_eq, div_lt_div_iff₀ hW2 hH2, one_mul, A32, Wd32 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        Hcap32 (by norm_num) (by norm_num) (by norm_num), mul_div_lt (by norm_num)]
      norm_num; linarith [ln_yl2.1, ln_yl2.2, ln_pl2.1, ln_pl2.2])
  have b1 : 0.18 < αr := by
    refine lt_trans ?_ a1
    rw [yl1_eq, lt_div_iff₀ hH1, Hcap32 (by norm_num) (by norm_num) (by norm_num), ← mul_div_assoc, div_lt_one (by norm_num)]
    norm_num; linarith [ln_yl1.2, ln_pl1.1]
  obtain ⟨τ, hτ, -, t2, t3⟩ := theorem6 (n := 3) (k := 2) h12 h23
  have ht := (abs_lt.1 (tau32 t2)).1
  obtain ⟨α, -, r1, -, r2, -⟩ := t3 (1 / 100) (by norm_num) (by norm_num)
  have b2 : α < 0.196 := by
    rw [r2 (by linarith)]
    unfold alphaZero
    rw [div_lt_iff₀ (W32_pos (by norm_num) (by norm_num)), W32 (by norm_num) (by norm_num), A32]
    norm_num; linarith [ln_d01.1]
  exact ⟨2 / 35, αr, α, hdet, hαr, r1, rfl, b1, b2, by linarith⟩

/-- **Low floors, regret**, for all `1≤k<n`: up to `a=a̲` randomizing the reserve captures the entire gain. -/
theorem three_two_gains_regret_low {n k : ℕ} {a lam : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a)
    (h : a ≤ aLow n k lam) :
    value lam (randReserve n k a 1) = value lam (univ : Set (Mechanism n k a 1)) ∧
    value lam (randReserve n k a 1) < value lam (detReserve n k a 1) := by
  have ho := aZero_order (n := n) hk hkn hlam
  have ha1 : a < 1 := h.trans_lt (aLow_spec hk hkn hlam).1.2
  refine ⟨?_, ((theorem3 hk hkn hlam).2.2.2.2.2 a ha0 ha1).2.2.2.2 (h.trans_lt ((ho.1.trans ho.2.1).trans ho.2.2.1))⟩
  obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam ha1
  rw [(theorem4 hk hkn hlam ha0 ha1).2.2, (theorem1 hk hkn hlam ha0 ha1 hS).2.2.2.2.2.1, VR_low hk hkn hlam ha0 ha1 h]

/-- **High floors**, for all `1≤k<n`: from `a₀` (regret) and `τ₀` (ratio) on, randomizing the reserve has no value, while
the unrestricted optimum is strictly better. -/
theorem three_two_gains_high {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (∀ (lam a : ℝ), 0 < lam → aZero n k lam ≤ a → a < 1 →
      value lam (randReserve n k a 1) = value lam (detReserve n k a 1) ∧
      value lam (univ : Set (Mechanism n k a 1)) < value lam (randReserve n k a 1)) ∧
    ∃ τ₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ Set.Ico τ₀ 1,
      ratio (randReserve n k a 1) = ratio (detReserve n k a 1) ∧
      ratio (randReserve n k a 1) < ratio (univ : Set (Mechanism n k a 1)) := by
  constructor
  · intro lam a hlam ha ha1
    have ho := aZero_order (n := n) hk hkn hlam
    have hr0 := (aLow_spec (n := n) hk hkn hlam).1.1
    have hr : aLow n k lam < a := ((ho.1.trans ho.2.1).trans ho.2.2.1).trans_le ha
    have ha0 := (hr0.trans hr).le
    refine ⟨le_antisymm ?_ ?_, (theorem2_standard hk hkn hlam ha0 ha1 hr).trans_le ?_⟩
    · exact value_mono detReserve_subset
    · exact not_lt.1 fun h => absurd (((theorem3 hk hkn hlam).2.2.2.2.2 a ha0 ha1).2.2.2.1 h) (not_lt.2 ha)
    · exact value_mono (randReserve_subset hk)
  · obtain ⟨τ₀, τₛ, t0, t1, t2, hall, -⟩ := proposition6 (n := n) (k := k) hk hkn
    refine ⟨τ₀, ⟨t0, t1.trans_lt t2⟩, fun a ha => ?_⟩
    have haI : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨t0.trans_le ha.1, ha.2⟩
    obtain ⟨α, -, -, r1, -, -, r2, -⟩ := hall a haI
    refine ⟨by rw [r1]; exact r2.2 ha.1, ?_⟩
    obtain ⟨τ, -, -, -, t3⟩ := theorem6 (n := n) (k := k) hk hkn
    obtain ⟨β, -, q1, -, -, -, -, -, q2, -⟩ := t3 a haI.1 haI.2
    rw [q1]
    exact (biSup_mono fun _ hM => randReserve_subset hk hM).trans_lt q2

end RMUA
