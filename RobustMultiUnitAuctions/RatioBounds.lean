import RobustMultiUnitAuctions.RatEval
import RobustMultiUnitAuctions.Lemma4

/-!
# Bounds on the maximin ratios from one trial point

Each lemma turns finitely many inequalities between rational numbers into a bound on the ratio of one class. The bounds for
the unrestricted class, the random reserve and the auction without a reserve use the direct formulas of Appendix E. The
bound for standard mechanisms is the one in Appendix E.3, which holds at every admissible pair `(π,r)`.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ}

theorem ratio_mono {a b : ℝ} {𝓒 𝓒' : Set (Mechanism n k a b)} (h : 𝓒 ⊆ 𝓒') : ratio 𝓒 ≤ ratio 𝓒' :=
  iSup₂_le fun M hM => le_iSup₂ (f := fun M (_ : M ∈ 𝓒') => worstRatio M) M (h hM)

/-! ### The upper bound for standard mechanisms (Appendix E.3) -/

/-- The numerator of the bound in Appendix E.3, with `y=πr`. -/
noncomputable def stdNum (n k : ℕ) (a y p : ℝ) : ℝ :=
  A n k y + n * ∑ j ∈ range k, binP (n - 1) j p * max (a * gj n k j p - y) 0

section std
variable {a p s : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n) (ha0 : 0 < a) (hp0 : 0 < p) (hp1 : p ≤ 1) (has : a < s) (hs1 : s ≤ 1)
include hk hkn ha0 hp0 hp1 has hs1

theorem Wd_pos : 0 < Wd n k a (p * s) p := by
  have h1 := Bench_pos (n := n) (k := k) ha0 hk hkn (isLaw_gap has.le (ha0.trans has) hs1 hp0 hp1)
  rwa [Bench_gap has.le (ha0.trans has) hs1 hp0 hp1 hkn (hk.trans hkn)] at h1

/-- **The upper bound on the ratio of standard mechanisms (Appendix E.3).** Every pair `(π,r)` with
`0<π≤1` and `a<r≤1` gives a bound. -/
theorem ratio_standard_le :
    ratio (standard n k a 1) ≤ ((stdNum n k a (p * s) p / Wd n k a (p * s) p : ℝ) : EReal) := by
  have hW := Wd_pos hk hkn ha0 hp0 hp1 has hs1
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨ρ, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  refine lt_of_le_of_lt ?_ h2
  rw [EReal.coe_lt_coe_iff, div_lt_iff₀ hW] at h1
  have hN : 0 ≤ stdNum n k a (p * s) p := by
    unfold stdNum
    have hs0 := ha0.trans has
    have hy1 : p * s ≤ 1 := by nlinarith
    have h3 := A_pos hk (hk.trans hkn) (mul_pos hp0 hs0) hy1
    have h4 : 0 ≤ ∑ j ∈ range k, binP (n - 1) j p * max (a * gj n k j p - p * s) 0 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (binP_nonneg hp0.le hp1) (le_max_right _ _)
    positivity
  have hρ : 0 ≤ ρ := by
    by_contra h; push Not at h
    nlinarith
  refine (ratio_lt_of_pos ha0 hk hkn _ (has.le.trans hs1) ?_).le
  refine lt_of_lt_of_le ?_ (le_iInf₂ fun M hM => lemma4 hk hkn hρ ha0.le hp0 hp1 has hs1 hM)
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
  unfold stdLower; unfold stdNum at h1; linarith

end std

/-! ### Trial points in `ℚ` -/

namespace RatEval

private theorem affine_neg {α β lo hi i : ℝ} (h1 : α + β * lo < 0) (h2 : α + β * hi < 0) (hl : lo ≤ i) (hh : i ≤ hi) :
    α + β * i < 0 := by
  rcases le_total 0 β with h | h <;> nlinarith

/-- `J`, `h`, `g` and `g_j` in `ℚ`. -/
noncomputable def J (n k : ℕ) (x : ℚ) : ℚ := (1 - x) * D n k x - L n k x
noncomputable def h (n k : ℕ) (x : ℚ) : ℚ := k * P (n - 1) k x / D n k x
noncomputable def g (n k : ℕ) (x : ℚ) : ℚ := x + L n k x / D n k x
noncomputable def gj (n k j : ℕ) (x : ℚ) : ℚ := x + (1 - x) * ((k - j) / (n - j))

section
variable (hk : 1 ≤ k) (hkn : k < n)
include hk hkn

theorem J_cast (x : ℚ) : ((J n k x : ℚ) : ℝ) = RMUA.J n k (x : ℝ) := by
  unfold J RMUA.J; push_cast; rw [D_cast hk hkn.le, L_cast (by omega) hkn.le]
theorem h_cast (x : ℚ) : ((h n k x : ℚ) : ℝ) = RMUA.h n k (x : ℝ) := by
  unfold h RMUA.h; push_cast; rw [D_cast hk hkn.le, P_cast]
theorem g_cast (x : ℚ) : ((g n k x : ℚ) : ℝ) = gg n k (x : ℝ) := by
  unfold g gg; push_cast; rw [D_cast hk hkn.le, L_cast (by omega) hkn.le]
theorem gj_cast (j : ℕ) (x : ℚ) : ((gj n k j x : ℚ) : ℝ) = RMUA.gj n k j (x : ℝ) := by
  unfold gj RMUA.gj; push_cast; rfl
end

/-- Left minus right in (E-2), multiplied by the denominators, as a function of `I(x)`. -/
noncomputable def optF (n k : ℕ) (a x i : ℚ) : ℚ :=
  J n k x * ((a - x) / (1 - x) * k + (1 - (a - x) / (1 - x)) * (A n k x + n * x * i)) -
    (i - L n k x) * ((a - x) / (1 - x) * k + (1 - (a - x) / (1 - x)) * A n k x)

section opt
variable (hk : 1 ≤ k) (hkn : k < n) {a x ρ : ℚ} (m : ℕ)
include hk hkn

theorem opt_value (hx : 0 < x) (hxd : x ≤ a) (ha : a < 1) :
    0 < I n k (x : ℝ) - RMUA.L n k x ∧ LamP n k (x : ℝ) = RMUA.J n k x / (I n k x - RMUA.L n k x) ∧
    value (LamP n k (x : ℝ)) (univ : Set (Mechanism n k (a : ℝ) 1)) =
      (((RMUA.J n k x * (((a : ℝ) - x) / (1 - x) * k + (1 - ((a : ℝ) - x) / (1 - x)) * (RMUA.A n k x + n * x * I n k x)) -
        (I n k x - RMUA.L n k x) * (((a : ℝ) - x) / (1 - x) * k + (1 - ((a : ℝ) - x) / (1 - x)) * RMUA.A n k x)) /
          (I n k x - RMUA.L n k x) : ℝ) : EReal) := by
  have hx' : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hx, by exact_mod_cast hxd.trans_lt ha⟩
  have hxd' : (x : ℝ) ≤ a := by exact_mod_cast hxd
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  have hl := LamP_pos hk hkn hx'
  have hρ := aHigh_LamP hk hkn hx'
  obtain ⟨e1, -, e3⟩ := table_high (a := (a : ℝ)) hk hkn hl (by rw [hρ]; exact hxd')
  have hJ := J_pos hk hkn hx'.1.le hx'.2
  have hIL : 0 < I n k (x : ℝ) - RMUA.L n k x := by
    rw [← HP_mul_J hk hkn hx'.1.le hx'.2]; exact mul_pos (HP_pos hk hkn hx') hJ
  have e : LamP n k (x : ℝ) = RMUA.J n k x / (I n k x - RMUA.L n k x) := by unfold LamP HP; rw [one_div_div]
  refine ⟨hIL, e, ?_⟩
  rw [value_univ hk hkn hl (hx'.1.le.trans hxd') ha', Vopt, e1, e3, hρ, e, EReal.coe_eq_coe_iff]
  unfold W
  generalize ((a : ℝ) - x) / (1 - x) = c
  field_simp
  ring

/-- The trial point gives a lower bound. -/
theorem opt_lower (H : 0 < x ∧ x ≤ a ∧ a < 1 ∧ x * 2 ^ m ≤ 1 ∧ optF n k a x (ILo n k m x) < 0 ∧
    optF n k a x (IHi n k m x) < 0 ∧ ρ * (IHi n k m x - L n k x) ≤ J n k x ∧ 0 ≤ ρ) :
    ((ρ : ℝ) : EReal) < ratio (univ : Set (Mechanism n k (a : ℝ) 1)) := by
  obtain ⟨hx, hxd, ha, hm, f1, f2, hr, hρ⟩ := H
  obtain ⟨hIL, e, hv⟩ := opt_value hk hkn hx hxd ha
  obtain ⟨i1, i2⟩ := I_bounds hk hkn m hx hm
  have ha0 : (0 : ℝ) < a := by exact_mod_cast hx.trans_le hxd
  refine lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ?_) (lt_ratio_of_neg (α := LamP n k (x : ℝ)) ha0 hk hkn.le _ (by exact_mod_cast ha.le) ?_)
  · rw [e, le_div_iff₀ hIL]
    have : ((ρ * (IHi n k m x - L n k x) : ℚ) : ℝ) ≤ ((J n k x : ℚ) : ℝ) := by exact_mod_cast hr
    push_cast at this
    rw [L_cast (by omega) hkn.le, J_cast hk hkn] at this
    have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
    nlinarith
  · rw [hv, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    refine div_neg_of_neg_of_pos ?_ hIL
    have g1 : ((optF n k a x (ILo n k m x) : ℚ) : ℝ) < 0 := by exact_mod_cast f1
    have g2 : ((optF n k a x (IHi n k m x) : ℚ) : ℝ) < 0 := by exact_mod_cast f2
    unfold optF at g1 g2; push_cast at g1 g2
    rw [L_cast (by omega) hkn.le, J_cast hk hkn, A_cast hkn.le] at g1 g2
    set c := ((a : ℝ) - x) / (1 - x)
    have := affine_neg (α := RMUA.J n k x * (c * k + (1 - c) * RMUA.A n k x) + RMUA.L n k x * (c * k + (1 - c) * RMUA.A n k x))
      (β := RMUA.J n k x * ((1 - c) * (n * x)) - (c * k + (1 - c) * RMUA.A n k x)) (by linarith) (by linarith) i1 i2
    linarith

/-- The trial point gives an upper bound. -/
theorem opt_upper (H : 0 < x ∧ x ≤ a ∧ a < 1 ∧ x * 2 ^ m ≤ 1 ∧ 0 < optF n k a x (ILo n k m x) ∧
    0 < optF n k a x (IHi n k m x) ∧ J n k x ≤ ρ * (ILo n k m x - L n k x) ∧ 0 ≤ ρ) :
    ratio (univ : Set (Mechanism n k (a : ℝ) 1)) < ((ρ : ℝ) : EReal) := by
  obtain ⟨hx, hxd, ha, hm, f1, f2, hr, hρ⟩ := H
  obtain ⟨hIL, e, hv⟩ := opt_value hk hkn hx hxd ha
  obtain ⟨i1, i2⟩ := I_bounds hk hkn m hx hm
  have ha0 : (0 : ℝ) < a := by exact_mod_cast hx.trans_le hxd
  refine lt_of_lt_of_le (ratio_lt_of_pos (α := LamP n k (x : ℝ)) ha0 hk hkn.le _ (by exact_mod_cast ha.le) ?_) (EReal.coe_le_coe_iff.2 ?_)
  · rw [hv, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    refine div_pos ?_ hIL
    have g1 : 0 < ((optF n k a x (ILo n k m x) : ℚ) : ℝ) := by exact_mod_cast f1
    have g2 : 0 < ((optF n k a x (IHi n k m x) : ℚ) : ℝ) := by exact_mod_cast f2
    unfold optF at g1 g2; push_cast at g1 g2
    rw [L_cast (by omega) hkn.le, J_cast hk hkn, A_cast hkn.le] at g1 g2
    set c := ((a : ℝ) - x) / (1 - x)
    have := affine_neg (α := -(RMUA.J n k x * (c * k + (1 - c) * RMUA.A n k x) + RMUA.L n k x * (c * k + (1 - c) * RMUA.A n k x)))
      (β := -(RMUA.J n k x * ((1 - c) * (n * x)) - (c * k + (1 - c) * RMUA.A n k x))) (by linarith) (by linarith) i1 i2
    linarith
  · rw [e, div_le_iff₀ hIL]
    have : ((J n k x : ℚ) : ℝ) ≤ ((ρ * (ILo n k m x - L n k x) : ℚ) : ℝ) := by exact_mod_cast hr
    push_cast at this
    rw [L_cast (by omega) hkn.le, J_cast hk hkn] at this
    have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
    nlinarith

end opt

/-! ### The auction without a reserve -/

/-- The minimax value without a reserve at the weight `h(p)`. -/
noncomputable def noF (n k : ℕ) (a p : ℚ) : ℚ := k * a * (h n k p - 1) + (1 - a) * (h n k p * A n k p - C n k p)

section rest
variable (hk : 1 ≤ k) (hkn : k < n) {a p ρ : ℚ} (m m' : ℕ)
include hk hkn

theorem no_value (ha0 : 0 < a) (ha : a < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    value (RMUA.h n k (p : ℝ)) (noReserve n k (a : ℝ) 1) = (((noF n k a p : ℚ) : ℝ) : EReal) := by
  have hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hp0, by exact_mod_cast hp1⟩
  rw [noReserve_value hk hkn (h_pos hk hkn hp.1 hp.2) (by exact_mod_cast ha0.le) (by exact_mod_cast ha)]
  unfold Va B noF
  rw [pZero_h hk hkn hp]; push_cast
  rw [h_cast hk hkn, A_cast hkn.le, C_cast hkn.le]

theorem no_lower (H : 0 < a ∧ a < 1 ∧ 0 < p ∧ p < 1 ∧ noF n k a p < 0 ∧ ρ ≤ h n k p) :
    ((ρ : ℝ) : EReal) < ratio (noReserve n k (a : ℝ) 1) := by
  obtain ⟨ha0, ha, hp0, hp1, hf, hr⟩ := H
  refine lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ?_) (lt_ratio_of_neg (α := RMUA.h n k (p : ℝ)) (by exact_mod_cast ha0)
    hk hkn.le _ (by exact_mod_cast ha.le) ?_)
  · rw [← h_cast hk hkn]; exact_mod_cast hr
  · rw [no_value hk hkn ha0 ha hp0 hp1, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact_mod_cast hf

theorem no_upper (H : 0 < a ∧ a < 1 ∧ 0 < p ∧ p < 1 ∧ 0 < noF n k a p ∧ h n k p ≤ ρ) :
    ratio (noReserve n k (a : ℝ) 1) < ((ρ : ℝ) : EReal) := by
  obtain ⟨ha0, ha, hp0, hp1, hf, hr⟩ := H
  refine lt_of_lt_of_le (ratio_lt_of_pos (α := RMUA.h n k (p : ℝ)) (by exact_mod_cast ha0)
    hk hkn.le _ (by exact_mod_cast ha.le) ?_) (EReal.coe_le_coe_iff.2 ?_)
  · rw [no_value hk hkn ha0 ha hp0 hp1, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact_mod_cast hf
  · rw [← h_cast hk hkn]; exact_mod_cast hr

/-- If `a ≥ a₀` at a weight above the ratio without a reserve, the best random reserve is no reserve. -/
theorem rand_eq_no (H : 0 < a ∧ a < 1 ∧ 0 < p ∧ p < 1 ∧ 0 < noF n k a p ∧ p ≤ a * g n k p) :
    ratio (randReserve n k (a : ℝ) 1) = ratio (noReserve n k (a : ℝ) 1) := by
  obtain ⟨ha0, ha, hp0, hp1, hf, hr⟩ := H
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  have hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hp0, by exact_mod_cast hp1⟩
  have hu := no_upper hk hkn (ρ := h n k p) ⟨ha0, ha, hp0, hp1, hf, le_rfl⟩
  obtain ⟨α, hα, h1, -, -, hV, -⟩ := ratio_floor hk hkn ha0' ha'
  rw [h1, EReal.coe_lt_coe_iff, h_cast hk hkn] at hu
  have hq := pZero_spec hk hkn hα.1
  have hqp : pZero n k α < p := by
    rw [← pZero_h hk hkn hp, pZero_lt_iff hk hkn hα.1 (h_pos hk hkn hp.1 hp.2)]; exact hu
  have h2 : aZero n k α ≤ a := by
    refine ((div_gg_strictMono hk hkn) hq.1 hp hqp).le.trans ?_
    beta_reduce
    rw [div_le_iff₀ (gg_pos hk hkn hp.1 hp.2.le), ← g_cast hk hkn]; exact_mod_cast hr
  rw [h1]
  refine ratio_eq_of_zero ha0' hk hkn.le _ ?_
  rw [(theorem4 (n := n) hk hkn hα.1 ha0'.le ha').2.2, VR_high hk hkn hα.1 ha0'.le ha' h2, hV]; rfl

/-! ### The random reserve -/

/-- `D(y)W-A(y)N` in (E-6), as a function of `I(y)-I(p)`. -/
noncomputable def randF (n k : ℕ) (a p i : ℚ) : ℚ :=
  D n k (a * g n k p) * (A n k (a * g n k p) + n * a * L n k p + n * (a * g n k p) * i) -
    A n k (a * g n k p) * (i + D n k p / h n k p)

theorem rand_value (ha0 : 0 < a) (ha : a < 1) (hp0 : 0 < p) (hp1 : p < 1) (hy : a * g n k p < p) :
    let y : ℝ := a * gg n k (p : ℝ)
    let N : ℝ := I n k y - I n k p + RMUA.D n k p / RMUA.h n k p
    0 < N ∧ 0 < Wd n k a y p ∧ 0 < RMUA.D n k y ∧
    value (RMUA.D n k y / N) (randReserve n k (a : ℝ) 1) =
      (((RMUA.D n k y * Wd n k a y p - RMUA.A n k y * N) / N : ℝ) : EReal) := by
  intro y N
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  have hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hp0, by exact_mod_cast hp1⟩
  have hy' : (a : ℝ) * gg n k p < p := by rw [← g_cast hk hkn]; exact_mod_cast hy
  have hym := dgg_mem hk hkn ha0' ha' hp.1 hp.2.le
  have hH := Hcap_pos hk hkn hym.1 hy' hp.2.le
  have hD := D_pos (n := n) hk hym.1.le hym.2
  have e : Hcap n k (a * gg n k (p : ℝ)) p = N / RMUA.D n k y := by unfold Hcap; rw [if_pos hy']
  have hN : 0 < N := by rw [e] at hH; exact (div_pos_iff_of_pos_right hD).1 hH
  obtain ⟨hW, hv⟩ := direct_value hk hkn ha0' ha' hp hy'
  refine ⟨hN, hW, hD, ?_⟩
  have h1 := (theorem4 (n := n) hk hkn (direct_weight_pos hk hkn ha0' ha' hp hy') ha0'.le ha').2.2
  rw [hv, e, one_div_div] at h1
  rw [h1, EReal.coe_eq_coe_iff]
  change Wd n k a y p * (RMUA.D n k y / N - RMUA.A n k y / Wd n k a y p) = _
  have hW' : Wd n k a y p ≠ 0 := hW.ne'
  field_simp

theorem rand_cast (hy0 : 0 < a * g n k p) (hp0 : 0 < p) (hm : a * g n k p * 2 ^ m ≤ 1) (hm' : p * 2 ^ m' ≤ 1) :
    ((ILo n k m (a * g n k p) - IHi n k m' p : ℚ) : ℝ) ≤ I n k (a * gg n k (p : ℝ)) - I n k p ∧
    I n k (a * gg n k (p : ℝ)) - I n k p ≤ ((IHi n k m (a * g n k p) - ILo n k m' p : ℚ) : ℝ) ∧
    ∀ i : ℚ, ((randF n k a p i : ℚ) : ℝ) = RMUA.D n k (a * gg n k (p : ℝ)) *
      (RMUA.A n k (a * gg n k (p : ℝ)) + n * a * RMUA.L n k p + n * (a * gg n k (p : ℝ)) * i) -
        RMUA.A n k (a * gg n k (p : ℝ)) * (i + RMUA.D n k p / RMUA.h n k p) := by
  obtain ⟨a1, a2⟩ := I_bounds hk hkn m hy0 hm
  obtain ⟨b1, b2⟩ := I_bounds hk hkn m' hp0 hm'
  have e : (((a * g n k p : ℚ)) : ℝ) = a * gg n k (p : ℝ) := by push_cast; rw [g_cast hk hkn]
  rw [e] at a1 a2
  refine ⟨by push_cast; linarith, by push_cast; linarith, fun i => ?_⟩
  unfold randF
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_natCast]
  rw [D_cast hk hkn.le, A_cast hkn.le, D_cast hk hkn.le, L_cast (by omega) hkn.le, h_cast hk hkn, e, g_cast hk hkn]

theorem rand_lower (H : 0 < a ∧ a < 1 ∧ 0 < p ∧ p < 1 ∧ 0 < a * g n k p ∧ a * g n k p < p ∧ a * g n k p * 2 ^ m ≤ 1 ∧ p * 2 ^ m' ≤ 1 ∧
    randF n k a p (ILo n k m (a * g n k p) - IHi n k m' p) < 0 ∧
    randF n k a p (IHi n k m (a * g n k p) - ILo n k m' p) < 0 ∧
    ρ * (IHi n k m (a * g n k p) - ILo n k m' p + D n k p / h n k p) ≤ D n k (a * g n k p) ∧ 0 ≤ ρ) :
    ((ρ : ℝ) : EReal) < ratio (randReserve n k (a : ℝ) 1) := by
  obtain ⟨ha0, ha, hp0, hp1, hy0, hy, hm, hm', f1, f2, hr, hρ⟩ := H
  obtain ⟨hN, hW, hD, hv⟩ := rand_value hk hkn ha0 ha hp0 hp1 hy
  obtain ⟨i1, i2, hc⟩ := rand_cast hk hkn m m' hy0 hp0 hm hm'
  refine lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ?_) (lt_ratio_of_neg (by exact_mod_cast ha0) hk hkn.le _ (by exact_mod_cast ha.le) (hv.trans_lt ?_))
  · rw [le_div_iff₀ hN]
    have : ((ρ * (IHi n k m (a * g n k p) - ILo n k m' p + D n k p / h n k p) : ℚ) : ℝ) ≤ ((D n k (a * g n k p) : ℚ) : ℝ) := by
      exact_mod_cast hr
    simp only [D_cast hk hkn.le, Rat.cast_mul, Rat.cast_add, Rat.cast_div, h_cast hk hkn, g_cast hk hkn] at this
    have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ') this
    linarith
  · rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    refine div_neg_of_neg_of_pos ?_ hN
    have g1 : ((randF n k a p (ILo n k m (a * g n k p) - IHi n k m' p) : ℚ) : ℝ) < 0 := by exact_mod_cast f1
    have g2 : ((randF n k a p (IHi n k m (a * g n k p) - ILo n k m' p) : ℚ) : ℝ) < 0 := by exact_mod_cast f2
    rw [hc] at g1 g2
    unfold Wd
    set y := (a : ℝ) * gg n k p
    have := affine_neg (α := RMUA.D n k y * (RMUA.A n k y + n * a * RMUA.L n k p) - RMUA.A n k y * (RMUA.D n k p / RMUA.h n k p))
      (β := RMUA.D n k y * (n * y) - RMUA.A n k y) (by linarith) (by linarith) i1 i2
    linarith

theorem rand_upper (H : 0 < a ∧ a < 1 ∧ 0 < p ∧ p < 1 ∧ 0 < a * g n k p ∧ a * g n k p < p ∧ a * g n k p * 2 ^ m ≤ 1 ∧ p * 2 ^ m' ≤ 1 ∧
    0 < randF n k a p (ILo n k m (a * g n k p) - IHi n k m' p) ∧
    0 < randF n k a p (IHi n k m (a * g n k p) - ILo n k m' p) ∧
    D n k (a * g n k p) ≤ ρ * (ILo n k m (a * g n k p) - IHi n k m' p + D n k p / h n k p) ∧ 0 ≤ ρ) :
    ratio (randReserve n k (a : ℝ) 1) < ((ρ : ℝ) : EReal) := by
  obtain ⟨ha0, ha, hp0, hp1, hy0, hy, hm, hm', f1, f2, hr, hρ⟩ := H
  obtain ⟨hN, hW, hD, hv⟩ := rand_value hk hkn ha0 ha hp0 hp1 hy
  obtain ⟨i1, i2, hc⟩ := rand_cast hk hkn m m' hy0 hp0 hm hm'
  refine lt_of_lt_of_le (ratio_lt_of_pos (by exact_mod_cast ha0) hk hkn.le _ (by exact_mod_cast ha.le) (lt_of_lt_of_eq ?_ hv.symm)) (EReal.coe_le_coe_iff.2 ?_)
  · rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    refine div_pos ?_ hN
    have g1 : 0 < ((randF n k a p (ILo n k m (a * g n k p) - IHi n k m' p) : ℚ) : ℝ) := by exact_mod_cast f1
    have g2 : 0 < ((randF n k a p (IHi n k m (a * g n k p) - ILo n k m' p) : ℚ) : ℝ) := by exact_mod_cast f2
    rw [hc] at g1 g2
    unfold Wd
    set y := (a : ℝ) * gg n k p
    have := affine_neg (α := -(RMUA.D n k y * (RMUA.A n k y + n * a * RMUA.L n k p) - RMUA.A n k y * (RMUA.D n k p / RMUA.h n k p)))
      (β := -(RMUA.D n k y * (n * y) - RMUA.A n k y)) (by linarith) (by linarith) i1 i2
    linarith
  · rw [div_le_iff₀ hN]
    have : ((D n k (a * g n k p) : ℚ) : ℝ) ≤ ((ρ * (ILo n k m (a * g n k p) - IHi n k m' p + D n k p / h n k p) : ℚ) : ℝ) := by
      exact_mod_cast hr
    simp only [D_cast hk hkn.le, Rat.cast_mul, Rat.cast_add, Rat.cast_div, h_cast hk hkn, g_cast hk hkn] at this
    have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
    refine le_trans this (mul_le_mul_of_nonneg_left ?_ hρ')
    linarith

/-! ### Standard mechanisms -/

/-- The numerator of the bound in Appendix E.3. -/
noncomputable def stdN (n k : ℕ) (a y p : ℚ) : ℚ := A n k y + n * sm (fun j => P (n - 1) j p * max (a * gj n k j p - y) 0) k

variable {s : ℚ}

/-- The bound of Appendix E.3 at `(π,r)=(p,s)` lies in `[ρ',ρ]`. -/
theorem std_bound {ρ' : ℚ} (H : 0 < a ∧ a < s ∧ s ≤ 1 ∧ 0 < p ∧ p < 1 ∧ p * s * 2 ^ m ≤ 1 ∧ p * 2 ^ m' ≤ 1 ∧ 0 ≤ ρ' ∧ 0 ≤ ρ ∧
    stdN n k a (p * s) p ≤ ρ * (A n k (p * s) + n * a * L n k p + n * (p * s) * (ILo n k m (p * s) - IHi n k m' p)) ∧
    ρ' * (A n k (p * s) + n * a * L n k p + n * (p * s) * (IHi n k m (p * s) - ILo n k m' p)) ≤ stdN n k a (p * s) p) :
    (ρ' : ℝ) ≤ stdNum n k a (p * s) p / Wd n k a (p * s) p ∧ stdNum n k a (p * s) p / Wd n k a (p * s) p ≤ (ρ : ℝ) ∧
    ratio (standard n k (a : ℝ) 1) ≤ ((stdNum n k a (p * s) p / Wd n k a (p * s) p : ℝ) : EReal) := by
  obtain ⟨ha0, has, hs1, hp0, hp1, hm, hm', hρ', hρ, h1, h2⟩ := H
  have hy0 : 0 < p * s := mul_pos hp0 (ha0.trans has)
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have has' : (a : ℝ) < s := by exact_mod_cast has
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1' : (p : ℝ) ≤ 1 := by exact_mod_cast hp1.le
  have hW := Wd_pos hk hkn.le ha0' hp0' hp1' has' hs1'
  obtain ⟨a1, a2⟩ := I_bounds hk hkn m hy0 hm
  obtain ⟨b1, b2⟩ := I_bounds hk hkn m' hp0 hm'
  have eN : ((stdN n k a (p * s) p : ℚ) : ℝ) = stdNum n k a (p * s) p := by
    unfold stdN stdNum
    rw [sm_eq]; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_max, Rat.cast_sub, Rat.cast_natCast, Rat.cast_zero,
      A_cast hkn.le, P_cast, gj_cast hk hkn]
  have g1 := (Rat.cast_le (K := ℝ)).2 h1
  have g2 := (Rat.cast_le (K := ℝ)).2 h2
  have hny : (0 : ℝ) ≤ n * (p * s) := by have : (0 : ℝ) < p * s := by exact_mod_cast hy0
                                         positivity
  have hρ1 : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ2 : (0 : ℝ) ≤ ρ' := by exact_mod_cast hρ'
  simp only [eN, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, A_cast hkn.le, L_cast (show 1 ≤ n by omega) hkn.le] at g1 g2
  push_cast at a1 a2
  refine ⟨?_, ?_, ratio_standard_le hk hkn.le ha0' hp0' hp1' has' hs1'⟩
  · rw [le_div_iff₀ hW]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ2) g2
    unfold Wd
    have := mul_le_mul_of_nonneg_left (show I n k ((p : ℝ) * s) - I n k p ≤ IHi n k m (p * s) - ILo n k m' p by linarith) hny
    linarith
  · rw [div_le_iff₀ hW]
    refine le_trans g1 (mul_le_mul_of_nonneg_left ?_ hρ1)
    unfold Wd
    have := mul_le_mul_of_nonneg_left (show (ILo n k m (p * s) : ℝ) - IHi n k m' p ≤ I n k ((p : ℝ) * s) - I n k p by linarith) hny
    linarith

/-- If `a<a_s` at a weight below the ratio without a reserve, some standard mechanism beats every random reserve. -/
theorem rand_lt_std (hk1 : 1 < k) (H : 0 < a ∧ a < 1 ∧ 0 < p ∧ p < 1 ∧ noF n k a p < 0 ∧ a * gj n k (k - 1) p < p) :
    ratio (randReserve n k (a : ℝ) 1) < ratio (standard n k (a : ℝ) 1) := by
  obtain ⟨ha0, ha, hp0, hp1, hf, hr⟩ := H
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  have hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hp0, by exact_mod_cast hp1⟩
  have hl := no_lower hk hkn (ρ := h n k p) ⟨ha0, ha, hp0, hp1, hf, le_rfl⟩
  obtain ⟨α, hα, h1, hz, -, hrc, -⟩ := ratio_rand hk hkn ha0' ha'
  have h2 := hl.trans_le (ratio_mono (noReserve_subset.trans detReserve_subset))
  rw [h1, EReal.coe_lt_coe_iff, h_cast hk hkn] at h2
  have hq := pZero_spec hk hkn hα.1
  have hqp : (p : ℝ) < pZero n k α := by
    rw [← pZero_h hk hkn hp, pZero_lt_iff hk hkn (h_pos hk hkn hp.1 hp.2) hα.1]; exact h2
  have h3 : (a : ℝ) < aS n k α := by
    unfold aS
    have hg := hq.1.1.trans (lt_gj_last hk hkn hq.1.2)
    rw [lt_div_iff₀ hg]
    have h4 : (a : ℝ) * RMUA.gj n k (k - 1) p < p := by rw [← gj_cast hk hkn]; exact_mod_cast hr
    rw [gj_last hk] at h4 ⊢
    have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
    set c : ℝ := n - k + 1
    have hc : 0 < c := by simp only [c]; linarith
    have e : ∀ z : ℝ, (a : ℝ) * (z + (1 - z) / c) = a * z + a * ((1 - z) / c) := fun z => by ring
    have h5 : (1 - pZero n k α) / c < (1 - p) / c := div_lt_div_of_pos_right (by linarith) hc
    rw [e] at h4 ⊢
    have h6 := mul_lt_mul_of_pos_left h5 ha0'
    nlinarith
  rw [h1]
  refine lt_ratio_of_neg ha0' hk hkn.le _ ha'.le ?_
  rw [← hz]
  exact (((theorem5 (n := n) hk hkn hα.1 ha0'.le ha').2.1 hk1).2.1 hrc h3).2

/-! ### The cutoff `τ` -/

/-- `J W - A (I-L)` as a function of `I`; it has the sign of `Λ-α₀`. -/
noncomputable def tauF (n k : ℕ) (x i : ℚ) : ℚ := J n k x * (A n k x + n * x * i) - A n k x * (i - L n k x)

theorem tau_sign {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ c > 0, LamP n k (x : ℝ) - alphaZero n k x = c * (RMUA.J n k x * (RMUA.A n k x + n * x * I n k x) -
      RMUA.A n k x * (I n k x - RMUA.L n k x)) := by
  have hx' : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hx0, by exact_mod_cast hx1⟩
  have hA := A_pos hk (by omega : 1 ≤ n) hx'.1 hx'.2.le
  have hW := hA.trans (A_lt_W hk hkn hx'.1 hx'.2)
  have hJ := J_pos hk hkn hx'.1.le hx'.2
  have hIL : 0 < I n k (x : ℝ) - RMUA.L n k x := by
    rw [← HP_mul_J hk hkn hx'.1.le hx'.2]; exact mul_pos (HP_pos hk hkn hx') hJ
  refine ⟨1 / ((I n k x - RMUA.L n k x) * W n k x), by positivity, ?_⟩
  unfold LamP HP alphaZero
  rw [one_div_div, div_sub_div _ _ hIL.ne' hW.ne']
  unfold W; ring

theorem tau_affine {x : ℚ} (hx : 0 < x) (hm : x * 2 ^ m ≤ 1) (hf : tauF n k x (ILo n k m x) < 0 ∧ tauF n k x (IHi n k m x) < 0) :
    RMUA.J n k x * (RMUA.A n k x + n * x * I n k x) - RMUA.A n k x * (I n k x - RMUA.L n k x) < 0 := by
  obtain ⟨i1, i2⟩ := I_bounds hk hkn m hx hm
  have g1 : ((tauF n k x (ILo n k m x) : ℚ) : ℝ) < 0 := by exact_mod_cast hf.1
  have g2 : ((tauF n k x (IHi n k m x) : ℚ) : ℝ) < 0 := by exact_mod_cast hf.2
  unfold tauF at g1 g2; push_cast at g1 g2
  rw [L_cast (by omega) hkn.le, J_cast hk hkn, A_cast hkn.le] at g1 g2
  have := affine_neg (α := RMUA.J n k x * RMUA.A n k x + RMUA.A n k x * RMUA.L n k x)
    (β := RMUA.J n k x * (n * x) - RMUA.A n k x) (by linarith) (by linarith) i1 i2
  linarith

theorem tau_affine' {x : ℚ} (hx : 0 < x) (hm : x * 2 ^ m ≤ 1) (hf : 0 < tauF n k x (ILo n k m x) ∧ 0 < tauF n k x (IHi n k m x)) :
    0 < RMUA.J n k x * (RMUA.A n k x + n * x * I n k x) - RMUA.A n k x * (I n k x - RMUA.L n k x) := by
  obtain ⟨i1, i2⟩ := I_bounds hk hkn m hx hm
  have g1 : 0 < ((tauF n k x (ILo n k m x) : ℚ) : ℝ) := by exact_mod_cast hf.1
  have g2 : 0 < ((tauF n k x (IHi n k m x) : ℚ) : ℝ) := by exact_mod_cast hf.2
  unfold tauF at g1 g2; push_cast at g1 g2
  rw [L_cast (by omega) hkn.le, J_cast hk hkn, A_cast hkn.le] at g1 g2
  have := affine_neg (α := -(RMUA.J n k x * RMUA.A n k x + RMUA.A n k x * RMUA.L n k x))
    (β := -(RMUA.J n k x * (n * x) - RMUA.A n k x)) (by linarith) (by linarith) i1 i2
  linarith

theorem lt_tau {x : ℚ} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (h0 : alphaZero n k τ = LamP n k τ)
    (H : 0 < x ∧ x < 1 ∧ x * 2 ^ m ≤ 1 ∧ tauF n k x (ILo n k m x) < 0 ∧ tauF n k x (IHi n k m x) < 0) : (x : ℝ) < τ := by
  obtain ⟨hx0, hx1, hm, hf⟩ := H
  obtain ⟨τ', hτ', e, -, h2⟩ := tau_crossing (n := n) hk hkn
  obtain rfl := (existsUnique_tau hk hkn).unique ⟨hτ, h0⟩ ⟨hτ', e⟩
  obtain ⟨c, hc, hs⟩ := tau_sign (n := n) hk hkn hx0 hx1
  have h3 := mul_neg_of_pos_of_neg hc (tau_affine hk hkn m hx0 hm hf)
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h | h
  · rw [← h, h0] at hs; rw [← h] at h3; linarith
  · have := h2 x ⟨h, by exact_mod_cast hx1⟩; linarith

theorem tau_lt {x : ℚ} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (h0 : alphaZero n k τ = LamP n k τ)
    (H : 0 < x ∧ x < 1 ∧ x * 2 ^ m ≤ 1 ∧ 0 < tauF n k x (ILo n k m x) ∧ 0 < tauF n k x (IHi n k m x)) : τ < (x : ℝ) := by
  obtain ⟨hx0, hx1, hm, hf⟩ := H
  obtain ⟨τ', hτ', e, h1, -⟩ := tau_crossing (n := n) hk hkn
  obtain rfl := (existsUnique_tau hk hkn).unique ⟨hτ, h0⟩ ⟨hτ', e⟩
  obtain ⟨c, hc, hs⟩ := tau_sign (n := n) hk hkn hx0 hx1
  have h3 := mul_pos hc (tau_affine' hk hkn m hx0 hm hf)
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h | h
  · rw [h, h0] at hs; rw [h] at h3; linarith
  · have := h1 x ⟨by exact_mod_cast hx0, h⟩; linarith

/-- Moderate support information: the ratio is `A(a)/W(a)`. -/
theorem mid_bounds {ρ' : ℚ} (H : (0 < a ∧ a < 1 ∧ a * 2 ^ m ≤ 1 ∧ tauF n k a (ILo n k m a) < 0 ∧ tauF n k a (IHi n k m a) < 0) ∧
    0 ≤ ρ' ∧ 0 ≤ ρ ∧ ρ' * (A n k a + n * a * IHi n k m a) < A n k a ∧ A n k a < ρ * (A n k a + n * a * ILo n k m a)) :
    ((ρ' : ℝ) : EReal) < ratio (univ : Set (Mechanism n k (a : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism n k (a : ℝ) 1)) < ((ρ : ℝ) : EReal) := by
  obtain ⟨H1, hρ', hρ, h1, h2⟩ := H
  have ha0 : (0 : ℝ) < a := by exact_mod_cast H1.1
  have ha1 : (a : ℝ) < 1 := by exact_mod_cast H1.2.1
  obtain ⟨τ, hτ, e, -, h⟩ := theorem6 (n := n) hk hkn
  have hdτ := lt_tau hk hkn m hτ e H1
  obtain ⟨α, hα, hr, -, ha, -⟩ := h a ha0 ha1
  rw [hr, ha hdτ.le, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
  have hA := A_pos hk (by omega : 1 ≤ n) ha0 ha1.le
  have hW := hA.trans (A_lt_W hk hkn ha0 ha1)
  obtain ⟨i1, i2⟩ := I_bounds hk hkn m H1.1 H1.2.2.1
  have g1 := (Rat.cast_lt (K := ℝ)).2 h1
  have g2 := (Rat.cast_lt (K := ℝ)).2 h2
  push_cast at g1 g2
  rw [A_cast hkn.le] at g1 g2
  have hρ1 : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ2 : (0 : ℝ) ≤ ρ' := by exact_mod_cast hρ'
  have hnd : (0 : ℝ) ≤ n * a := by positivity
  unfold alphaZero
  rw [lt_div_iff₀ hW, div_lt_iff₀ hW]
  unfold W
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hρ2) g1
    have := mul_le_mul_of_nonneg_left i2 hnd; linarith
  · refine lt_of_lt_of_le g2 (mul_le_mul_of_nonneg_left ?_ hρ1)
    have := mul_le_mul_of_nonneg_left i1 hnd; linarith

end rest
end RatEval
end RMUA
