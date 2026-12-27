import RobustMultiUnitAuctions.LogBounds

/-!
# Two units and three buyers under ordinary regret

The running example of Figure 2, including its dash-dotted curves, the reserve cutoffs of Table 2
and the regrets of all classes in Section 5.2. Every decimal is stated with the rounding error implied by its last digit and is proved from
the rational enclosures of `LogBounds.lean`.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

private theorem h12 : 1 ≤ 2 := by norm_num
private theorem h23 : 2 < 3 := by norm_num

theorem HV32 {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    HV 3 2 q = (-Real.log q - (1 - q ^ 2) / 2) / (1 - q ^ 2) := by unfold HV; rw [I32 h0 h1, D32]
theorem HP32 {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    HP 3 2 q = (-Real.log q - (1 - q ^ 2) / 2 - (2 / 3 - q + q ^ 3 / 3)) / (1 / 3 - q ^ 2 + 2 * q ^ 3 / 3) := by
  unfold HP; rw [I32 h0 h1, L32, J32]

/-- `a̲ ≃ 0.2440`. -/
theorem aLow32 : |aLow 3 2 1 - 0.2440| < 0.00005 := by
  have hr := aLow_spec h12 h23 one_pos
  have hm := HV_strictAntiOn (n := 3) h12 h23
  have h := hr.2
  rw [one_mul] at h
  have a1 : aLow 3 2 1 < 4881 / 20000 := by
    rw [← hm.lt_iff_gt (by constructor <;> norm_num) hr.1, h, HV32 (by norm_num) (by norm_num), div_lt_one (by norm_num)]
    linarith [ln_r2.2]
  have a2 : 4879 / 20000 < aLow 3 2 1 := by
    rw [← hm.lt_iff_gt hr.1 (by constructor <;> norm_num), h, HV32 (by norm_num) (by norm_num), one_lt_div (by norm_num)]
    linarith [ln_r1.1]
  rw [abs_lt]; constructor <;> linarith

/-- `a̅ ≃ 0.3905`. -/
theorem aHigh32 : |aHigh 3 2 1 - 0.3905| < 0.00005 := by
  have hr := aHigh_spec h12 h23 one_pos
  have hm := HP_strictAntiOn (n := 3) h12 h23
  have h := hr.2
  rw [one_mul] at h
  have a1 : aHigh 3 2 1 < 7811 / 20000 := by
    rw [← hm.lt_iff_gt (by constructor <;> norm_num) hr.1, h, HP32 (by norm_num) (by norm_num), div_lt_one (by norm_num)]
    linarith [ln_rho2.2]
  have a2 : 7809 / 20000 < aHigh 3 2 1 := by
    rw [← hm.lt_iff_gt hr.1 (by constructor <;> norm_num), h, HP32 (by norm_num) (by norm_num), one_lt_div (by norm_num)]
    linarith [ln_rho1.1]
  rw [abs_lt]; constructor <;> linarith

theorem mid32 : aLow 3 2 1 < 3 / 10 ∧ 3 / 10 < aHigh 3 2 1 := by
  have h1 := abs_lt.1 aLow32
  have h2 := abs_lt.1 aHigh32
  constructor <;> linarith

theorem Gam32 {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : Gam 3 2 q =
    (-Real.log q - (1 - q ^ 2) / 2) - (2 / 3 - q + q ^ 3 / 3) - (1 / 3 - q ^ 2 + 2 * q ^ 3 / 3) *
      ((-Real.log q - (1 - q ^ 2) / 2) / (1 - q ^ 2)) := by
  rw [Gam_eq h12 h23 h0.le h1, HV32 h0 h1.le, I32 h0 h1.le, L32, J32]

theorem Delta32 : Delta 3 2 1 (3 / 10) = -Real.log (3 / 10) - 273 / 250 := by
  unfold Delta; rw [I32 (by norm_num) (by norm_num), L32, J32]; ring

/-- **The running example (Figure 2).** At `λ=1` on `[0.3,1]`: the two cutoffs, the switch `s⋆≃0.8526` from Vickrey to pooling, the
probability `0.6921` of a Vickrey auction, the oracle's earnings `1.5471`, the seller's earnings
`A(0.3)=0.873` and the regret `0.6741`. -/
theorem running_example :
    |aLow 3 2 1 - 0.2440| < 0.00005 ∧ |aHigh 3 2 1 - 0.3905| < 0.00005 ∧
    (∀ {S : Set ℝ} (hS : FormatRule 3 2 1 (xOpt 3 2 1 (3 / 10)) (cOpt 3 2 1 (3 / 10)) S),
      let ℓ := thrLottery (thrHyp_opt (a := 3 / 10) h12 h23 one_pos (by norm_num)) hS
      let M := (Mstar (a := 3 / 10) h12 h23 one_pos (by norm_num) (by norm_num) hS).toMechanism
      (∃ s ∈ Set.Ioo (3 / 10 : ℝ) 1, |s - 0.8526| < 0.00005 ∧ (∀ᵐ t ∂ℓ.KV, t ≤ s) ∧ (∀ᵐ t ∂ℓ.KP, s ≤ t) ∧
        |ℓ.KV.real Set.univ - 0.6921| < 0.00005 ∧ ℓ.KP.real Set.univ = 1 - ℓ.KV.real Set.univ) ∧
      Rev M (Fstar 3 2 1 (3 / 10)) = ((0.873 : ℝ) : EReal)) ∧
    A 3 2 (3 / 10) = 0.873 ∧
    |Bench 3 2 (Fstar 3 2 1 (3 / 10)) - 1.5471| < 0.00005 ∧
    value 1 (univ : Set (Mechanism 3 2 (3 / 10) 1)) = ((Vopt 3 2 1 (3 / 10) : ℝ) : EReal) ∧
    |Vopt 3 2 1 (3 / 10) - 0.6741| < 0.00005 := by
  obtain ⟨m1, m2⟩ := mid32
  obtain ⟨e1, e2, e3⟩ := table_mid (n := 3) (k := 2) m1 m2
  have hA : A 3 2 (3 / 10 : ℝ) = 0.873 := by rw [A32]; norm_num
  have hW : W 3 2 (3 / 10 : ℝ) = 0.873 + 0.9 * (-Real.log (3 / 10) - 0.455) := by
    unfold W; rw [hA, I32 (by norm_num) (by norm_num)]; norm_num
  refine ⟨aLow32, aHigh32, fun {S} hS => ?_, hA, ?_, ?_, ?_⟩
  · intro ℓ M
    have H := thrHyp_opt (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num)
    have hu : erU (xOpt 3 2 1 (3 / 10)) (cOpt 3 2 1 (3 / 10)) = 3 / 10 := by rw [erU_table h12 h23 one_pos, e2]
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨s, ⟨hs, hs1, hs2, hs3⟩, -⟩, -, -⟩ := (theorem1_formats h12 h23 one_pos (by norm_num) hS).2.2 m1 m2
      have hqs : ∀ t, qs (xOpt 3 2 1 (3 / 10)) (cOpt 3 2 1 (3 / 10)) t = 3 / 10 / t := fun t => by
        rw [e1, e3]; unfold qs; ring
      have hsu : s ∈ Set.Ioo (erU (xOpt 3 2 1 (3 / 10)) (cOpt 3 2 1 (3 / 10))) 1 := by rw [hu]; exact hs
      have hGam : Gam 3 2 (3 / 10 / s) = Delta 3 2 1 (3 / 10) := by
        have h1 := H.GP_sub_GV hsu
        rw [← hs2, sub_self, mul_zero, one_mul, hqs, e1] at h1; linarith
      have hs0 : 0 < s := lt_trans (by norm_num) hs.1
      have hqI : 3 / 10 / s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hs0).2 hs.1⟩
      have hG := Gam_strictAntiOn (n := 3) h12 h23
      have q1 : 17593 / 50000 < 3 / 10 / s := by
        rw [← hG.lt_iff_gt hqI (by constructor <;> norm_num), hGam, Delta32, Gam32 (by norm_num) (by norm_num)]
        norm_num
        linarith [ln_sw1.1, ln_sw1.2, ln_d3.1, ln_d3.2]
      have q2 : 3 / 10 / s < 8797 / 25000 := by
        rw [← hG.lt_iff_gt (by constructor <;> norm_num) hqI, hGam, Delta32, Gam32 (by norm_num) (by norm_num)]
        norm_num
        linarith [ln_sw2.1, ln_sw2.2, ln_d3.1, ln_d3.2]
      have hV : GV 3 2 1 (xOpt 3 2 1 (3 / 10)) (cOpt 3 2 1 (3 / 10)) s = HV 3 2 (3 / 10 / s) := by
        unfold GV; rw [hqs, one_mul]
      have hVm := HV_strictAntiOn (n := 3) h12 h23
      have v1 : HV 3 2 (3 / 10 / s) < 0.69215 := by
        refine (hVm (by constructor <;> norm_num) hqI q1).trans ?_
        rw [HV32 (by norm_num) (by norm_num), div_lt_iff₀ (by norm_num)]
        norm_num; linarith [ln_sw1.2]
      have v2 : 0.69205 < HV 3 2 (3 / 10 / s) := by
        refine lt_trans ?_ (hVm hqI (by constructor <;> norm_num) q2)
        rw [HV32 (by norm_num) (by norm_num), lt_div_iff₀ (by norm_num)]
        norm_num; linarith [ln_sw2.1]
      obtain ⟨-, hcdf, -, -, -, aeV, aeP⟩ := theorem1_lottery (a := 3 / 10) h12 h23 one_pos (by norm_num) hS
      have aV : ∀ᵐ t ∂ℓ.KV, t ≤ s := by
        filter_upwards [aeV] with t ht
        rw [e2] at ht
        by_contra hc
        exact hS.pool t (by rw [hu]; exact ht.1) (hs3 t ⟨not_le.1 hc, ht.1.2⟩) ht.2
      have aP : ∀ᵐ t ∂ℓ.KP, s ≤ t := by
        filter_upwards [aeP] with t ht
        rw [e2] at ht
        by_contra hc
        exact ht.2 (hS.vick t (by rw [hu]; exact ht.1) (hs1 t ⟨ht.1.1, not_le.1 hc⟩))
      have hP0 : ℓ.KP {s} = 0 := by
        change (volume.restrict (Set.Ioo (3 / 10 : ℝ) 1)).withDensity _ {s} = 0
        exact withDensity_absolutelyContinuous _ _ (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (by simp))
      have c1 := hcdf s (by rw [e2]; exact ⟨hs.1.le, hs.2⟩)
      have hP : ℓ.KP (Set.Iic s) = 0 := by
        refine measure_mono_null (t := {s} ∪ {t | ¬ s ≤ t}) (fun t ht => ?_) (measure_union_null hP0 (ae_iff.1 aP))
        rcases (show t ≤ s from ht).eq_or_lt with h | h
        · exact Or.inl h
        · exact Or.inr (not_le.2 h)
      have hVu : ℓ.KV (Set.Iic s) = ℓ.KV Set.univ :=
        measure_congr (by filter_upwards [aV] with t ht; exact propext ⟨fun _ => trivial, fun _ => ht⟩)
      haveI : IsProbabilityMeasure (ℓ.KV + ℓ.KP) := ℓ.prob
      haveI : IsFiniteMeasure ℓ.KV := isFiniteMeasure_of_le (ℓ.KV + ℓ.KP) (Measure.le_add_right le_rfl)
      haveI : IsFiniteMeasure ℓ.KP := isFiniteMeasure_of_le (ℓ.KV + ℓ.KP) (Measure.le_add_left le_rfl)
      have hKV : ℓ.KV.real Set.univ = HV 3 2 (3 / 10 / s) := by
        have h1 : ℓ.cdf s = ℓ.KV.real (Set.Iic s) + ℓ.KP.real (Set.Iic s) := measureReal_add_apply
        rw [measureReal_def ℓ.KP, hP, measureReal_def ℓ.KV, hVu, ← measureReal_def] at h1
        have h2 : ℓ.cdf s = _ := c1
        rw [h2] at h1
        unfold Gthr at h1
        rw [← hs2, max_self, hV] at h1
        simpa using h1.symm
      have htot : ℓ.KV.real Set.univ + ℓ.KP.real Set.univ = 1 := by
        rw [← measureReal_add_apply]; exact probReal_univ
      refine ⟨s, hs, ?_, aV, aP, ?_, by linarith⟩
      · rw [lt_div_iff₀ hs0] at q1
        rw [div_lt_iff₀ hs0] at q2
        rw [abs_lt]; constructor <;> linarith
      · rw [hKV, abs_lt]; constructor <;> linarith
    · have := (theorem1_earnings (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num) (by norm_num) hS).2
      rw [this, e1, e3, hA]; norm_num
  · obtain ⟨S, hS⟩ := exists_formatRule (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num)
    rw [(theorem1_earnings (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num) (by norm_num) hS).1, e1, e3, hW, abs_lt]
    constructor <;> norm_num <;> linarith [ln_d3.1, ln_d3.2]
  · obtain ⟨S, hS⟩ := exists_formatRule (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num)
    exact (theorem1 (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num) (by norm_num) hS).2.2.2.2.2.1
  · unfold Vopt; rw [e1, e3, hW, hA, abs_lt]
    constructor <;> norm_num <;> linarith [ln_d3.1, ln_d3.2]

/-! ### Reserves -/

theorem pZero32_one : 3 * pZero 3 2 1 ^ 2 = 1 ∧ 0.577350 < pZero 3 2 1 ∧ pZero 3 2 1 < 0.577351 := by
  obtain ⟨h1, h2⟩ := pZero32 one_pos
  have h : 3 * pZero 3 2 1 ^ 2 = 1 := by linarith
  refine ⟨h, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc <;> nlinarith [h1.1]

theorem B32_one : B 3 2 1 (pZero 3 2 1) = 2 * pZero 3 2 1 := by
  unfold B; rw [A32, C32]; linear_combination (-pZero 3 2 1) * pZero32_one.1

/-- `q_f=(√3-1)/2`, `V_f` and `a_f ≃ 0.1764`. -/
theorem aF32 : 2 * qf 3 2 1 ^ 2 + 2 * qf 3 2 1 = 1 ∧ 0.95 < Vf 3 2 1 ∧ |aF 3 2 1 - 0.1764| < 0.00005 := by
  obtain ⟨h1, h2⟩ := qf_spec h12 h23 one_pos
  obtain ⟨p1, p2, p3⟩ := pZero32_one
  have q1 : qf 3 2 1 < 1 := h1.2.trans (by linarith)
  have hL := L_pos (n := 3) h12 h1.1.le q1
  have hq : 2 * qf 3 2 1 ^ 2 + 2 * qf 3 2 1 = 1 := by
    unfold zeta at h2
    rw [div_eq_one_iff_eq hL.ne', D32, L32] at h2
    have h3 : (qf 3 2 1 - 1) * (2 * qf 3 2 1 ^ 2 + 2 * qf 3 2 1 - 1) = 0 := by linear_combination (-(3 / 2 : ℝ)) * h2
    rcases mul_eq_zero.1 h3 with h | h <;> linarith
  have b1 : 0.366025 < qf 3 2 1 := by by_contra hc; push Not at hc; nlinarith [h1.1]
  have b2 : qf 3 2 1 < 0.366026 := by by_contra hc; push Not at hc; nlinarith [h1.1]
  have hc : qf 3 2 1 ^ 3 = 3 / 2 * qf 3 2 1 / 1 - 1 / 2 := by
    linear_combination (qf 3 2 1 / 2 - 1 / 2) * hq
  have hV : Vf 3 2 1 = 2 - (3 * qf 3 2 1 - qf 3 2 1 ^ 3) := by unfold Vf; rw [A32]; norm_num
  rw [hc] at hV
  refine ⟨hq, by rw [hV]; linarith, ?_⟩
  unfold aF
  rw [B32_one, hV, abs_lt]
  have hp : 0 < 2 * pZero 3 2 1 + ((2 : ℕ) : ℝ) * (1 - 1) := by linarith
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]; norm_num; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; norm_num; linarith

/-- `a₀ ≃ 0.7149`. -/
theorem aZero32 : |aZero 3 2 1 - 0.7149| < 0.00005 := by
  obtain ⟨p1, p2, p3⟩ := pZero32_one
  have hp : 0 < pZero 3 2 1 := by linarith
  unfold aZero
  rw [gg32 hp.le (by linarith), abs_lt]
  have h2 : 0 < 2 * (1 + pZero 3 2 1 + pZero 3 2 1 ^ 2) / (3 * (1 + pZero 3 2 1)) := by positivity
  have h3 : 0 < 3 * (1 + pZero 3 2 1) := by positivity
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h2, ← mul_div_assoc, div_lt_iff₀ h3]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h2, ← mul_div_assoc, lt_div_iff₀ h3]; nlinarith

theorem aS32 : 0.73 < aS 3 2 1 := by
  obtain ⟨p1, p2, p3⟩ := pZero32_one
  unfold aS
  rw [show (2 : ℕ) - 1 = 1 from rfl, gj32, lt_div_iff₀ (by linarith)]; linarith

theorem Hcap32 {q p : ℝ} (h0 : 0 < q) (hqp : q < p) (hp : p < 1) : Hcap 3 2 q p =
    ((-Real.log q - (1 - q ^ 2) / 2) - (-Real.log p - (1 - p ^ 2) / 2) + (1 - p ^ 2) ^ 2 / (2 * p ^ 2)) / (1 - q ^ 2) := by
  have hp0 := h0.trans hqp
  have h1 : 1 - p ^ 2 ≠ 0 := by nlinarith
  rw [Hcap_of_lt hqp]; unfold Ncap
  rw [I32 h0 (hqp.trans hp).le, I32 hp0 hp.le, D32, D32, h32]
  congr 2
  field_simp

theorem y1_eq : (3 / 10 : ℝ) * gg 3 2 (3887107 / 5000000) = 59545135829449 / 222177675000000 := by
  rw [gg32 (by norm_num) (by norm_num)]; norm_num
theorem y2_eq : (3 / 10 : ℝ) * gg 3 2 (971777 / 1250000) = 3721571787729 / 13886106250000 := by
  rw [gg32 (by norm_num) (by norm_num)]; norm_num

theorem pR32 : 3887107 / 5000000 < pR 3 2 1 (3 / 10) ∧ pR 3 2 1 (3 / 10) < 971777 / 1250000 := by
  have ha : (3 / 10 : ℝ) ∈ Set.Ioo (aLow 3 2 1) (aZero 3 2 1) :=
    ⟨mid32.1, by linarith [(abs_lt.1 aZero32).1]⟩
  obtain ⟨h1, h2⟩ := pR_mid h12 h23 one_pos ha
  have h0 := (pZero32 one_pos).1.1.trans h1.1
  rw [one_mul] at h2
  constructor
  · by_contra hc
    push Not at hc
    have h3 : Hcap 3 2 (3 / 10 * gg 3 2 (3887107 / 5000000)) (3887107 / 5000000) ≤ 1 := by
      rw [← h2]
      rcases hc.eq_or_lt with h | h
      · rw [← h]
      · exact (mid_strictAnti h12 h23 (by norm_num) (by norm_num) h0 h (by norm_num)).le
    rw [y1_eq, Hcap32 (by norm_num) (by norm_num) (by norm_num), div_le_one (by norm_num)] at h3
    norm_num at h3; linarith [ln_y1.1, ln_p1.2]
  · by_contra hc
    push Not at hc
    have h3 : 1 ≤ Hcap 3 2 (3 / 10 * gg 3 2 (971777 / 1250000)) (971777 / 1250000) := by
      rw [← h2]
      rcases hc.eq_or_lt with h | h
      · rw [← h]
      · exact (mid_strictAnti h12 h23 (by norm_num) (by norm_num) (by norm_num) h h1.2.le).le
    rw [y2_eq, Hcap32 (by norm_num) (by norm_num) (by norm_num), one_le_div (by norm_num)] at h3
    norm_num at h3; linarith [ln_y2.2, ln_p2.1]

/-- **The dash-dotted curves of Figure 2**, at `a=0.3`. The seller's reserve CDF is flat at `0.3273` on `[a,s)` with
`s≃0.3447`; nature puts probability `0.2226` on the floor, while the unrestricted worst law has no atom there. Both
worst laws have an atom at one. -/
theorem running_example_reserve :
    (∃ ℓ : Lottery (3 / 10) 1, ℓ.KP = 0 ∧
      IsOptimal 1 (randReserve 3 2 (3 / 10) 1)
        (lotteryAuction (by norm_num) (by norm_num) h23.le ℓ).toMechanism ∧
      ∃ β s : ℝ, |β - 0.3273| < 0.00005 ∧ |s - 0.3447| < 0.00005 ∧
        ℓ.KV.real {3 / 10} = β ∧ ∀ t ∈ Set.Ico (3 / 10) s, ℓ.cdf t = β) ∧
    |(FR 3 2 1 (3 / 10)).real {3 / 10} - 0.2226| < 0.00005 ∧
    (Fstar 3 2 1 (3 / 10)).real {3 / 10} = 0 ∧
    0 < (FR 3 2 1 (3 / 10)).real {1} ∧ 0 < (Fstar 3 2 1 (3 / 10)).real {1} := by
  have ha : (3 / 10 : ℝ) ∈ Set.Ioo (aLow 3 2 1) (aZero 3 2 1) :=
    ⟨mid32.1, by linarith [(abs_lt.1 aZero32).1]⟩
  have H := resHyp_table (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num) (by norm_num)
  obtain ⟨p1, p2⟩ := pR32
  obtain ⟨-, ⟨ℓ, hKP, hcdf, hopt, -⟩, -⟩ :=
    theorem4 (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num) (by norm_num)
  have g1 := gg_strictMonoOn (n := 3) h12 h23 (a := 3887107 / 5000000) (b := pR 3 2 1 (3 / 10)) (by constructor <;> norm_num) ⟨by linarith, by linarith⟩ p1
  have g2 := gg_strictMonoOn (n := 3) h12 h23 (b := 971777 / 1250000) (a := pR 3 2 1 (3 / 10)) ⟨by linarith, by linarith⟩ (by constructor <;> norm_num) p2
  have y1 := y1_eq
  have y2 := y2_eq
  have hs := sR_mid (n := 3) (k := 2) ha
  have hp0 : 0 < pR 3 2 1 (3 / 10) := by linarith
  have hsb : |sR 3 2 1 (3 / 10) - 0.3447| < 0.00005 := by
    rw [hs, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp0]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp0]; linarith
  have hsd : 3 / 10 < sR 3 2 1 (3 / 10) := by linarith [(abs_lt.1 hsb).1]
  have hcd : ∀ t ∈ Set.Ico (3 / 10) (sR 3 2 1 (3 / 10)), ℓ.cdf t = 1 / h 3 2 (pR 3 2 1 (3 / 10)) := fun t ht => by
    rw [hcdf t ⟨ht.1, ht.2.le.trans H.hs1⟩]; unfold Kcdf; rw [if_pos ht.2]
  refine ⟨⟨ℓ, hKP, hopt, _, _, ?_, hsb, ?_, hcd⟩, ?_, ?_, ?_, ?_⟩
  · rw [h32, one_div_div, abs_lt]
    have : 0 < 2 * pR 3 2 1 (3 / 10) ^ 2 := by positivity
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ this]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ this]; nlinarith
  · rw [← hcd (3 / 10) ⟨le_rfl, hsd⟩]
    unfold Lottery.cdf
    rw [hKP, add_zero, measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [ℓ.suppV] with t ht
    exact propext ⟨fun h => (show t = 3 / 10 from h).le, fun h => le_antisymm h ht.1⟩
  · unfold FR; rw [gap_atom_floor H.has H.hs0 H.hs1 H.hp0 H.hp1 (by norm_num), abs_lt]
    constructor <;> linarith
  · have H' := thrHyp_opt (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num)
    exact erLaw_singleton H'.hx H'.hx1.le H'.hc (by norm_num)
  · unfold FR; rw [gap_atom_one H.has H.hs0 H.hs1 H.hp0 H.hp1 (by norm_num)]; exact mul_pos H.hp0 H.hs0
  · rw [(theorem1_law (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos (by norm_num)).2.2.2.2]
    exact (xOpt_mem (a := 3 / 10) h12 h23 one_pos (by norm_num)).1

/-- `V_R ≃ 0.68344`. -/
theorem VR32 : |VR 3 2 1 (3 / 10) - 0.68344| < 0.000005 := by
  have ha : (3 / 10 : ℝ) ∈ Set.Ioo (aLow 3 2 1) (aZero 3 2 1) :=
    ⟨mid32.1, by linarith [(abs_lt.1 aZero32).1]⟩
  obtain ⟨p1, p2⟩ := pR32
  have hI : ∀ {x y : ℝ}, 0 < x → x < y → y ≤ 1 → I 3 2 y ≤ I 3 2 x := fun {x y} h0 h1 h2 => by
    rw [I32 h0 (h1.le.trans h2), I32 (h0.trans h1) h2]
    have h3 := Real.log_le_sub_one_of_pos (show 0 < x / y from div_pos h0 (h0.trans h1))
    rw [Real.log_div h0.ne' (h0.trans h1).ne'] at h3
    have h4 : 1 - x / y ≥ (y ^ 2 - x ^ 2) / 2 := by
      have hy := h0.trans h1
      rw [ge_iff_le, ← sub_nonneg]
      have : 1 - x / y - (y ^ 2 - x ^ 2) / 2 = (y - x) * (2 - y * (y + x)) / (2 * y) := by field_simp; ring
      rw [this]
      have : y * (y + x) ≤ 2 := by nlinarith
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have g1 := gg_strictMonoOn (n := 3) h12 h23 (a := 3887107 / 5000000) (b := pR 3 2 1 (3 / 10)) (by constructor <;> norm_num) ⟨by linarith, by linarith⟩ p1
  have g2 := gg_strictMonoOn (n := 3) h12 h23 (b := 971777 / 1250000) (a := pR 3 2 1 (3 / 10)) ⟨by linarith, by linarith⟩ (by constructor <;> norm_num) p2
  have y1 := y1_eq
  have y2 := y2_eq
  rw [VR_eq h12 h23 one_pos (by norm_num) (by norm_num), sR_mid ha]
  set p := pR 3 2 1 (3 / 10)
  have hp0 : 0 < p := by linarith
  have e : p * (3 / 10 * gg 3 2 p / p) = 3 / 10 * gg 3 2 p := by field_simp
  rw [e]
  set y := 3 / 10 * gg 3 2 p with hy
  have b1 : 59545135829449 / 222177675000000 < y := by linarith
  have b2 : y < 3721571787729 / 13886106250000 := by linarith
  have i1 := hI (by norm_num) b1 (by linarith)
  have i2 := hI (by linarith) b2 (by norm_num)
  have i3 := hI (by norm_num) p1 (by linarith)
  have i4 := hI hp0 p2 (by norm_num)
  rw [I32 (q := 59545135829449 / 222177675000000) (by norm_num) (by norm_num)] at i1
  rw [I32 (q := 3721571787729 / 13886106250000) (by norm_num) (by norm_num)] at i2
  rw [I32 (q := 3887107 / 5000000) (by norm_num) (by norm_num)] at i3
  rw [I32 (q := 971777 / 1250000) (by norm_num) (by norm_num)] at i4
  norm_num at i1 i2 i3 i4
  have u1 : I 3 2 y - I 3 2 p ≤ 0.7986921 := by linarith [ln_y1.2, ln_p2.1]
  have u2 : 0.7986917 ≤ I 3 2 y - I 3 2 p := by linarith [ln_y2.1, ln_p1.2]
  have c1 := pow_lt_pow_left₀ p1 (by norm_num) (three_ne_zero)
  have c2 := pow_lt_pow_left₀ p2 hp0.le (three_ne_zero)
  norm_num at c1 c2
  have l1 : L 3 2 p ≤ 0.0458659 := by rw [L32]; linarith
  have l2 : 0.0458653 ≤ L 3 2 p := by rw [L32]; linarith
  have m1 : y * (I 3 2 y - I 3 2 p) ≤ 0.2680069 * 0.7986921 := by
    refine mul_le_mul (by linarith) u1 (by linarith) (by norm_num)
  have m2 : 0.2680068 * 0.7986917 ≤ y * (I 3 2 y - I 3 2 p) := by
    refine mul_le_mul (by linarith) u2 (by norm_num) (by linarith)
  unfold Wd
  rw [abs_lt]
  constructor <;> norm_num <;> linarith

/-- `V_a = V_D ≃ 0.80829`. -/
theorem Va32 : |Va 3 2 1 (3 / 10) - 0.80829| < 0.000005 := by
  obtain ⟨p1, p2, p3⟩ := pZero32_one
  have q1 : 0.5773502 < pZero 3 2 1 := by by_contra hc; push Not at hc; nlinarith
  unfold Va; rw [B32_one, abs_lt]
  constructor <;> norm_num <;> linarith

/-- **Two units and three buyers, regrets of all classes (end of Section 5.2)** (`n=3`, `k=2`, `[0.3,1]`, `λ=1`), together with the claims that the unrestricted
auction uses both formats and that the best standard mechanism lies strictly between the last two rows. -/
theorem three_two_regret :
    (∃ v : ℝ, value 1 (noReserve 3 2 (3 / 10) 1) = ((v : ℝ) : EReal) ∧ |v - 0.80829| < 0.000005) ∧
    (∃ v : ℝ, value 1 (detReserve 3 2 (3 / 10) 1) = ((v : ℝ) : EReal) ∧ |v - 0.80829| < 0.000005) ∧
    (∃ v : ℝ, value 1 (randReserve 3 2 (3 / 10) 1) = ((v : ℝ) : EReal) ∧ |v - 0.68344| < 0.000005) ∧
    (∃ v : ℝ, value 1 (univ : Set (Mechanism 3 2 (3 / 10) 1)) = ((v : ℝ) : EReal) ∧ |v - 0.67408| < 0.000005) ∧
    value 1 (univ : Set (Mechanism 3 2 (3 / 10) 1)) < value 1 (standard 3 2 (3 / 10) 1) ∧
    value 1 (standard 3 2 (3 / 10) 1) < value 1 (randReserve 3 2 (3 / 10) 1) ∧
    ∀ {S : Set ℝ} (hS : FormatRule 3 2 1 (xOpt 3 2 1 (3 / 10)) (cOpt 3 2 1 (3 / 10)) S),
      let ℓ := thrLottery (thrHyp_opt (a := 3 / 10) h12 h23 one_pos (by norm_num)) hS
      ℓ.KV ≠ 0 ∧ ℓ.KP ≠ 0 := by
  have ha0 : (0 : ℝ) ≤ 3 / 10 := by norm_num
  have ha1 : (3 / 10 : ℝ) < 1 := by norm_num
  have h5 := (theorem5 (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos ha0 ha1).2.1 (by norm_num)
  have h5' := h5.2.1 mid32.1 (by linarith [aS32])
  obtain ⟨S, hS⟩ := exists_formatRule (n := 3) (k := 2) (lam := 1) (a := 3 / 10) h12 h23 one_pos ha1
  refine ⟨⟨_, noReserve_value h12 h23 one_pos ha0 ha1, Va32⟩, ⟨_, ?_, Va32⟩,
    ⟨_, (theorem4 (n := 3) (k := 2) h12 h23 one_pos ha0 ha1).2.2, VR32⟩,
    ⟨_, (theorem1 h12 h23 one_pos ha0 ha1 hS).2.2.2.2.2.1, ?_⟩, h5'.1, h5'.2,
    fun hS' => ((theorem1_formats h12 h23 one_pos ha1 hS').2.2 mid32.1 mid32.2).2⟩
  · rw [((theorem3 (n := 3) (k := 2) h12 h23 one_pos).2.2.2.2.2 _ ha0 ha1).1, min_eq_right]
    linarith [(abs_lt.1 Va32).2, aF32.2.1]
  · obtain ⟨e1, e2, e3⟩ := table_mid (n := 3) (k := 2) mid32.1 mid32.2
    unfold Vopt W; rw [e1, e3, I32 (by norm_num) (by norm_num), abs_lt]
    constructor <;> norm_num <;> linarith [ln_d3.1, ln_d3.2]

end RMUA
