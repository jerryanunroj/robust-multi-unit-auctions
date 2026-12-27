import RobustMultiUnitAuctions.Proposition6

/-!
# Computing the optimal randomized-reserve ratio (E-6)
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a lam α p q : ℝ}

/-- `p/g(p)=ζ(p)/(1+ζ(p))`. -/
theorem div_gg_eq (hk : 1 ≤ k) (h0 : 0 < p) (h1 : p < 1) :
    p / gg n k p = zeta n k p / (1 + zeta n k p) := by
  have hL := L_pos (n := n) hk h0.le h1
  have hD := D_pos (n := n) hk h0.le h1
  unfold gg zeta
  have h2 : p + L n k p / D n k p ≠ 0 := by have := div_pos hL hD; positivity
  have h3 : 1 + p * D n k p / L n k p ≠ 0 := by have := div_pos (mul_pos h0 hD) hL; positivity
  rw [div_eq_div_iff h2 h3]
  field_simp
  ring

theorem div_gg_strictMono (hk : 1 ≤ k) (hkn : k < n) : StrictMonoOn (fun p => p / gg n k p) (Set.Ioo 0 1) := by
  intro p hp z hz hpz
  beta_reduce
  rw [div_gg_eq hk hp.1 hp.2, div_gg_eq hk hz.1 hz.2]
  have h1 := zeta_strictMono hk hkn ⟨hp.1.le, hp.2⟩ ⟨hz.1.le, hz.2⟩ hpz
  have h2 := (h_pos hk hkn hp.1 hp.2).trans (h_lt_zeta hk hkn hp.1 hp.2)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith

/-- The range `y<p` with `y=ag(p)` is an interval ending at one. -/
theorem direct_range (hk : 1 ≤ k) (hkn : k < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (h : a * gg n k p < p)
    (hq : q ∈ Set.Ioo p 1) : a * gg n k q < q := by
  have hq0 := hp.1.trans hq.1
  have h1 := gg_pos (n := n) hk hkn hp.1 hp.2.le
  have h2 := gg_pos (n := n) hk hkn hq0 hq.2.le
  rw [← lt_div_iff₀ h1] at h
  rw [← lt_div_iff₀ h2]
  exact h.trans (div_gg_strictMono hk hkn hp ⟨hq0, hq.2⟩ hq.1)

section
variable (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 < a) (ha1 : a < 1)
include hk hkn ha0 ha1

/-- The weight `λ(p)=1/H(ag(p);p)`. -/
theorem direct_weight_pos (hp : p ∈ Set.Ioo (0 : ℝ) 1) (h : a * gg n k p < p) :
    0 < 1 / Hcap n k (a * gg n k p) p :=
  one_div_pos.2 (Hcap_pos hk hkn (dgg_mem hk hkn ha0 ha1 hp.1 hp.2.le).1 h hp.2.le)

theorem direct_weight_strictMono (hp : p ∈ Set.Ioo (0 : ℝ) 1) (h : a * gg n k p < p)
    (hq : q ∈ Set.Ioo p 1) : 1 / Hcap n k (a * gg n k p) p < 1 / Hcap n k (a * gg n k q) q :=
  one_div_lt_one_div_of_lt (Hcap_pos hk hkn (dgg_mem hk hkn ha0 ha1 (hp.1.trans hq.1) hq.2.le).1
    (direct_range hk hkn hp h hq) hq.2.le) (mid_strictAnti hk hkn ha0 ha1 hp.1 hq.1 hq.2.le)

/-- At the weight `λ(p)` the floor is in the middle regime of Theorem 4, whose solution is `p`. -/
theorem direct_regime (hp : p ∈ Set.Ioo (0 : ℝ) 1) (h : a * gg n k p < p) :
    let l := 1 / Hcap n k (a * gg n k p) p
    pZero n k l < p ∧ a ∈ Set.Ioo (aLow n k l) (aZero n k l) ∧ pR n k l a = p := by
  intro l
  have hl : 0 < l := direct_weight_pos hk hkn ha0 ha1 hp h
  have hy := dgg_mem hk hkn ha0 ha1 hp.1 hp.2.le
  have hH := Hcap_pos hk hkn hy.1 h hp.2.le
  have hroot : l * Hcap n k (a * gg n k p) p = 1 := one_div_mul_cancel hH.ne'
  have hhp := h_pos hk hkn hp.1 hp.2
  have h1 : pZero n k l < p := by
    rw [← pZero_h hk hkn hp, pZero_lt_iff hk hkn hl hhp]
    have := inv_h_lt_Hcap hk hkn hy.1 h hp.2.le
    exact (one_div_lt hH hhp).2 this
  have h2 : aLow n k l < a := by
    have h3 := mid_strictAnti hk hkn ha0 ha1 hp.1 hp.2 le_rfl
    rw [gg_one hkn, mul_one, Hcap_one hkn ha1] at h3
    rw [← Theta_pos_iff hk hkn hl ⟨ha0, ha1⟩, Theta_eq hk ha0.le ha1]
    have h4 := mul_lt_mul_of_pos_left h3 hl
    rw [hroot] at h4
    exact mul_pos (D_pos hk ha0.le ha1) (by linarith)
  have h3 : a < aZero n k l := by
    by_contra hc
    exact absurd hroot (no_root_high hk hkn hl ha1 (not_lt.1 hc) ⟨h1, hp.2⟩).ne
  exact ⟨h1, ⟨h2, h3⟩, (mid_root hk hkn hl ⟨h2, h3⟩).unique (pR_mid hk hkn hl ⟨h2, h3⟩) ⟨⟨h1, hp.2⟩, hroot⟩⟩

/-- `V_R(λ(p),a)=λ(p)W_d(y,p)-A(y)`, so left minus right in (E-6) has the sign of the value. -/
theorem direct_value (hp : p ∈ Set.Ioo (0 : ℝ) 1) (h : a * gg n k p < p) :
    let y := a * gg n k p
    let l := 1 / Hcap n k y p
    0 < Wd n k a y p ∧ VR n k l a = Wd n k a y p * (l - A n k y / Wd n k a y p) := by
  intro y l
  have hl : 0 < l := direct_weight_pos hk hkn ha0 ha1 hp h
  obtain ⟨-, hm, hpR⟩ := direct_regime hk hkn ha0 ha1 hp h
  have hW : 0 < Wd n k a y p := by
    have H := resHyp_table (n := n) hk hkn hl ha0.le ha1
    have h1 := Bench_pos (n := n) (k := k) ha0 hk hkn.le H.isLaw
    rw [Bench_gap H.has H.hs0 H.hs1 H.hp0 H.hp1 hkn.le (by omega : 1 ≤ n), sR_mid hm, hpR,
      mul_div_cancel₀ _ hp.1.ne'] at h1
    exact h1
  refine ⟨hW, ?_⟩
  rw [VR_eq hk hkn hl ha0.le ha1, sR_mid hm, hpR, mul_div_cancel₀ _ hp.1.ne']
  field_simp
  ring

/-- **Equation (E-6).** When flexibility raises the ratio (`a<τ₀` in Proposition 6), the equation
`1/H(y;p)=A(y)/W_d(y,p)`, `y=ag(p)`, has exactly one solution with `y<p<1`, and the common value of its
sides is `α_rand`. The difference of the sides changes sign once, from negative to positive. -/
theorem ratio_direct (hτ : ratio (randReserve n k a 1) ≠ ratio (noReserve n k a 1)) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, a * gg n k p < p ∧
      1 / Hcap n k (a * gg n k p) p = A n k (a * gg n k p) / Wd n k a (a * gg n k p) p ∧
      ratio (randReserve n k a 1) = ((1 / Hcap n k (a * gg n k p) p : ℝ) : EReal) ∧
      (∀ q ∈ Set.Ioo (0 : ℝ) 1, a * gg n k q < q →
        (1 / Hcap n k (a * gg n k q) q = A n k (a * gg n k q) / Wd n k a (a * gg n k q) q → q = p) ∧
        (q < p → 1 / Hcap n k (a * gg n k q) q < A n k (a * gg n k q) / Wd n k a (a * gg n k q) q) ∧
        (p < q → A n k (a * gg n k q) / Wd n k a (a * gg n k q) q < 1 / Hcap n k (a * gg n k q) q)) := by
  obtain ⟨α, hα, hr, hz, hV, hrc, -⟩ := ratio_rand hk hkn ha0 ha1
  have n1 : noReserve n k a 1 ⊆ randReserve n k a 1 := noReserve_subset.trans detReserve_subset
  have ha2 : a < aZero n k α := by
    by_contra hc
    push Not at hc
    refine hτ ?_
    rw [hr, eq_comm]
    refine ratio_eq_of_zero ha0 hk hkn.le _ ?_
    rw [noReserve_value hk hkn hα.1 ha0.le ha1, ← VR_high hk hkn hα.1 ha0.le ha1 hc, hV]; rfl
  obtain ⟨hp, hroot⟩ := pR_mid hk hkn hα.1 ⟨hrc, ha2⟩
  set p := pR n k α a
  have hp0 : 0 < p := (pZero_spec hk hkn hα.1).1.1.trans hp.1
  have hpI : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp.2⟩
  have hy : a * gg n k p < p := mid_root_lt hk hkn hα.1 hp hroot
  have hy0 := (dgg_mem hk hkn ha0 ha1 hp0 hp.2.le).1
  have hl : 1 / Hcap n k (a * gg n k p) p = α := by
    rw [div_eq_iff (Hcap_pos hk hkn hy0 hy hp.2.le).ne', hroot]
  have sgn : ∀ q ∈ Set.Ioo (0 : ℝ) 1, a * gg n k q < q →
      value (1 / Hcap n k (a * gg n k q) q) (randReserve n k a 1) =
        ((Wd n k a (a * gg n k q) q * (1 / Hcap n k (a * gg n k q) q -
          A n k (a * gg n k q) / Wd n k a (a * gg n k q) q) : ℝ) : EReal) := fun q hq hyq => by
    rw [(theorem4 (n := n) hk hkn (direct_weight_pos hk hkn ha0 ha1 hq hyq) ha0.le ha1).2.2,
      (direct_value hk hkn ha0 ha1 hq hyq).2]
  have lt1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, a * gg n k q < q → q < p →
      1 / Hcap n k (a * gg n k q) q < A n k (a * gg n k q) / Wd n k a (a * gg n k q) q := by
    intro q hq hyq hqp
    have h1 := direct_weight_strictMono hk hkn ha0 ha1 hq hyq ⟨hqp, hp.2⟩
    rw [hl] at h1
    have h2 := (ratio_sign ha0 ha1.le hk hkn.le n1 _).1.1 (hr ▸ EReal.coe_lt_coe_iff.2 h1)
    rw [sgn q hq hyq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h2
    have h3 := (direct_value hk hkn ha0 ha1 hq hyq).1
    exact sub_neg.1 (neg_of_mul_neg_right h2 h3.le)
  have lt2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, a * gg n k q < q → p < q →
      A n k (a * gg n k q) / Wd n k a (a * gg n k q) q < 1 / Hcap n k (a * gg n k q) q := by
    intro q hq hyq hqp
    have h1 := direct_weight_strictMono hk hkn ha0 ha1 hpI hy ⟨hqp, hq.2⟩
    rw [hl] at h1
    have h2 := (ratio_sign ha0 ha1.le hk hkn.le n1 _).2.2.1 (hr ▸ EReal.coe_lt_coe_iff.2 h1)
    rw [sgn q hq hyq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h2
    have h3 := (direct_value hk hkn ha0 ha1 hq hyq).1
    exact sub_pos.1 ((mul_pos_iff_of_pos_left h3).1 h2)
  refine ⟨p, hpI, hy, ?_, by rw [hl, hr], fun q hq hyq => ⟨fun h => ?_, lt1 q hq hyq, lt2 q hq hyq⟩⟩
  · have h2 := sgn p hpI hy
    rw [hl, hz, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h2
    have h3 := (direct_value hk hkn ha0 ha1 hpI hy).1
    rw [hl]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left h3.ne')
  · rcases lt_trichotomy q p with h1 | h1 | h1
    · exact absurd h (lt1 q hq hyq h1).ne
    · exact h1
    · exact absurd h (lt2 q hq hyq h1).ne'

end

end RMUA
