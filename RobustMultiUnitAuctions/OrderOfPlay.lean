import RobustMultiUnitAuctions.KnownLaw
import RobustMultiUnitAuctions.Ratio

/-!
# Proposition 4: no saddle point for standard mechanisms (Proposition 4, Appendix D.4)
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a lam p q z : ℝ} {F : Measure ℝ}

/-- `λW(q)-A(q)`. -/
noncomputable def EE (n k : ℕ) (lam q : ℝ) : ℝ := lam * W n k q - A n k q

/-- The function `Φ` of Appendix D.4 in closed form. -/
noncomputable def PhiS (n k : ℕ) (lam a z : ℝ) : ℝ :=
  EE n k lam z - a * EE n k lam (min 1 (z / a)) + a * (k * (lam - 1))

theorem EE_one (hkn : k ≤ n) : EE n k lam 1 = k * (lam - 1) := by
  unfold EE W; rw [A_one hkn, I_one]; ring

theorem hasDerivAt_EE (h : 0 < q) : HasDerivAt (EE n k lam) (-(n * Theta n k lam q)) q := by
  refine (((hasDerivAt_W h).const_mul lam).sub (hasDerivAt_A q)).congr_deriv ?_
  unfold Theta; ring

theorem hasDerivAt_Theta (hk : 1 ≤ k) (h : 0 < q) :
    HasDerivAt (Theta n k lam) (lam * (D n k q / q) - dD n k q) q := by
  refine ((hasDerivAt_D hk q).sub ((hasDerivAt_I h).const_mul lam)).congr_deriv ?_
  ring

section
variable (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam)
include hk hkn hlam

theorem Theta'_nonneg (h0 : 0 < q) (h1 : q ≤ pZero n k lam) : 0 ≤ lam * (D n k q / q) - dD n k q := by
  have hp := pZero_spec hk hkn hlam
  have hq1 : q < 1 := h1.trans_lt hp.1.2
  rw [dD_eq hk hkn h0 hq1]
  have h2 : h n k q ≤ lam := by
    rw [← hp.2]; exact (h_strictMonoOn hk hkn).monotoneOn ⟨h0.le, hq1⟩ ⟨hp.1.1.le, hp.1.2⟩ h1
  have h3 : 0 ≤ D n k q / q := div_nonneg (D_nonneg h0.le hq1.le) h0.le
  have : lam * (D n k q / q) - h n k q * D n k q / q = (lam - h n k q) * (D n k q / q) := by ring
  rw [this]; exact mul_nonneg (by linarith) h3

theorem Theta'_neg (h0 : pZero n k lam < q) (h1 : q < 1) : lam * (D n k q / q) - dD n k q < 0 := by
  have hp := pZero_spec hk hkn hlam
  have hq0 : 0 < q := hp.1.1.trans h0
  rw [dD_eq hk hkn hq0 h1]
  have h2 : lam < h n k q := by
    rw [← hp.2]; exact h_strictMonoOn hk hkn ⟨hp.1.1.le, hp.1.2⟩ ⟨hq0.le, h1⟩ h0
  have h3 : 0 < D n k q / q := div_pos (D_pos hk hq0.le h1) hq0
  have : lam * (D n k q / q) - h n k q * D n k q / q = (lam - h n k q) * (D n k q / q) := by ring
  rw [this]; exact mul_neg_of_neg_of_pos (by linarith) h3

/-- `Θ` is uniquely maximized at `π₀`. -/
theorem Theta_lt_pZero (h0 : 0 < q) (h1 : q ≤ 1) (hne : q ≠ pZero n k lam) :
    Theta n k lam q < Theta n k lam (pZero n k lam) := by
  have hp := pZero_spec hk hkn hlam
  rcases lt_or_gt_of_ne hne with hh | hh
  · refine strictMonoOn_of_deriv_pos (convex_Icc q (pZero n k lam))
      (fun t ht => (hasDerivAt_Theta hk (h0.trans_le ht.1)).continuousAt.continuousWithinAt) (fun t ht => ?_)
      ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩ hh
    rw [interior_Icc] at ht
    have ht0 := h0.trans ht.1
    have ht1 := ht.2.trans hp.1.2
    rw [(hasDerivAt_Theta hk ht0).deriv, dD_eq hk hkn ht0 ht1]
    have h2 : h n k t < lam := by
      rw [← hp.2]; exact h_strictMonoOn hk hkn ⟨ht0.le, ht1⟩ ⟨hp.1.1.le, hp.1.2⟩ ht.2
    have : lam * (D n k t / t) - h n k t * D n k t / t = (lam - h n k t) * (D n k t / t) := by ring
    rw [this]; exact mul_pos (by linarith) (div_pos (D_pos hk ht0.le ht1) ht0)
  · refine strictAntiOn_of_deriv_neg (convex_Icc (pZero n k lam) q)
      (fun t ht => (hasDerivAt_Theta hk (hp.1.1.trans_le ht.1)).continuousAt.continuousWithinAt) (fun t ht => ?_)
      ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩ hh
    rw [interior_Icc] at ht
    rw [(hasDerivAt_Theta hk (hp.1.1.trans ht.1)).deriv]
    exact Theta'_neg hk hkn hlam ht.1 (ht.2.trans_le h1)

/-! ### The seller's loss at a known law -/

/-- The three integrals behind `Φ`. -/
theorem phi_integrals (hz0 : 0 < z) (hzp : z ≤ p) (hp1 : p ≤ 1) :
    (n * ∫ q in (0 : ℝ)..z, (lam * D n k q - q * dD n k q)) = B n k lam z ∧
    (n * ∫ q in z..p, z * (lam * (D n k q / q) - dD n k q)) = n * z * (Theta n k lam p - Theta n k lam z) ∧
    (n * ∫ q in p..1, a * (lam * D n k q - q * dD n k q)) = a * (B n k lam 1 - B n k lam p) := by
  have hb : ∀ q, HasDerivAt (B n k lam) (n * (lam * D n k q - q * dD n k q)) q := fun q => by
    refine (((hasDerivAt_A q).const_mul lam).sub (hasDerivAt_C q)).congr_deriv ?_
    rw [← q_mul_dD hk hkn]; ring
  have hcb : Continuous fun q => (n : ℝ) * (lam * D n k q - q * dD n k q) :=
    continuous_const.mul ((continuous_D.const_mul _).sub (continuous_id.mul continuous_dD))
  refine ⟨?_, ?_, ?_⟩
  · rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hb q) (hcb.intervalIntegrable _ _)]
    unfold B; rw [A_zero, C_zero]; ring
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Theta n k lam) (fun q hq => hasDerivAt_Theta hk (hz0.trans_le (by
        rw [Set.uIcc_of_le hzp] at hq; exact hq.1))) ?_]; · ring
    · refine ContinuousOn.intervalIntegrable fun q hq => ?_
      rw [Set.uIcc_of_le hzp] at hq
      have : q ≠ 0 := (hz0.trans_le hq.1).ne'
      exact ((continuous_const.continuousAt.mul (continuous_D.continuousAt.div continuousAt_id this)).sub
        continuous_dD.continuousAt).continuousWithinAt
  · rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q (_ : q ∈ Set.uIcc p 1) => hb q)
      (hcb.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at this
    linear_combination a * this

theorem phi_closed (ha0 : 0 < a) (hz0 : 0 < z) (hzp : z ≤ min 1 (z / a)) :
    B n k lam z + n * z * (Theta n k lam (min 1 (z / a)) - Theta n k lam z) +
      a * (B n k lam 1 - B n k lam (min 1 (z / a))) = PhiS n k lam a z := by
  set p := min 1 (z / a)
  have hp0 : 0 < p := hz0.trans_le hzp
  have e : ∀ q, 0 < q → EE n k lam q = B n k lam q - n * q * Theta n k lam q := fun q _ => by
    unfold EE W B Theta; linear_combination -(A_sub_C (n := n) (k := k) q)
  have h1 : B n k lam 1 = k * (lam - 1) := by unfold B; rw [A_one hkn.le, C_one hkn]; ring
  have h2 : (z - a * p) * Theta n k lam p = 0 := by
    rcases min_choice 1 (z / a) with h | h
    · have : Theta n k lam p = 0 := by
        rw [show p = 1 from h]; unfold Theta; rw [D_one hkn, I_one]; ring
      rw [this, mul_zero]
    · rw [show p = z / a from h, mul_div_cancel₀ _ ha0.ne']; ring
  unfold PhiS
  rw [e z hz0, e p hp0, h1]
  linear_combination (n : ℝ) * h2

variable (ha0 : 0 < a) (ha1 : a < 1)
include ha0 ha1

/-- **The loss of a standard seller who knows `F`** is at most `Φ(z)+nε` for some `z∈[aπ₀,π₀]`. -/
theorem known_loss (hF : IsLaw a 1 F) : ∃ z ∈ Set.Icc (a * pZero n k lam) (pZero n k lam), ∀ ε > 0,
    ∃ M : CoinMechanism n k a 1, M.ExPostTruthful ∧ M.toMechanism ∈ standard n k a 1 ∧
      loss lam M.toMechanism F ≤ ((PhiS n k lam a z + n * ε : ℝ) : EReal) := by
  haveI := hF.prob
  have hp0 := (pZero_spec hk hkn hlam).1
  set p₀ := pZero n k lam
  set v := vq F a
  have hv : ∀ q, v q ∈ Set.Icc a 1 := vq_mem ha1.le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set S := (fun q => q * v q) '' Set.Icc 0 p₀
  have hSne : S.Nonempty := ⟨_, p₀, ⟨hp0.1.le, le_rfl⟩, rfl⟩
  have hSle : ∀ y ∈ S, y ≤ p₀ := by
    rintro _ ⟨q, hq, rfl⟩
    exact (mul_le_of_le_one_right hq.1 (hv q).2).trans hq.2
  have hSb : BddAbove S := ⟨p₀, hSle⟩
  set ζ := sSup S
  have hζle : ∀ q ∈ Set.Icc 0 p₀, q * v q ≤ ζ := fun q hq => le_csSup hSb ⟨q, hq, rfl⟩
  have hζ1 : ζ ≤ p₀ := csSup_le hSne hSle
  have hζ0 : a * p₀ ≤ ζ := by
    refine le_trans ?_ (hζle p₀ ⟨hp0.1.le, le_rfl⟩)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hv p₀).1 hp0.1.le
  have hζpos : 0 < ζ := (mul_pos ha0 hp0.1).trans_le hζ0
  refine ⟨ζ, ⟨hζ0, hζ1⟩, fun ε hε => ?_⟩
  obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hq₀ε⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self ζ hε)
  beta_reduce at hq₀ε
  set ζ' := q₀ * v q₀
  have hζ' : ζ' ≤ ζ := hζle q₀ hq₀
  classical
  set zf : ℝ → ℝ := fun q => if q ≤ p₀ then q else if q * v q < ζ' then q₀ else q
  have hvm : Measurable v := measurable_vq ha1.le
  have hzm : Measurable zf := Measurable.ite measurableSet_Iic measurable_id
    (Measurable.ite (measurableSet_lt (measurable_id.mul hvm) measurable_const) measurable_const measurable_id)
  have hz1 : ∀ q ∈ Set.Icc (0 : ℝ) 1, zf q ∈ Set.Icc 0 q := fun q hq => by
    simp only [zf]
    split_ifs with h1 h2
    · exact ⟨hq.1, le_rfl⟩
    · exact ⟨hq₀.1, hq₀.2.trans (not_le.1 h1).le⟩
    · exact ⟨hq.1, le_rfl⟩
  obtain ⟨M, hM1, hM2, hM3⟩ := known_revenue hk hkn ha0.le ha1.le hF hzm hz1
  refine ⟨M, hM1, hM2, (loss_le_iff _ _ _ _).2 (le_trans (EReal.coe_le_coe_iff.2 ?_) hM3)⟩
  set G : ℝ → ℝ := fun q => zf q * v (zf q)
  have hG1 : ∀ q ≤ p₀, G q = q * v q := fun q hq => by simp only [G, zf, if_pos hq]
  have hG2 : ∀ q, p₀ < q → max ζ (q * v q) - ε ≤ G q := fun q hq => by
    simp only [G, zf, if_neg (not_le.2 hq)]
    split_ifs with h
    · change _ ≤ ζ'
      rw [max_eq_left (h.le.trans hζ')]; exact hq₀ε.le
    · rcases max_cases ζ (q * v q) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
      · linarith [not_lt.1 h]
      · linarith
  obtain ⟨iD, hBench⟩ := Bench_vq (n := n) (k := k) hk hkn.le ha1.le hF
  have iG : IntervalIntegrable (fun q => dD n k q * G q) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      (continuous_dD (n := n) (k := k)).continuousOn
    refine Integrable.of_bound (C := C)
      (continuous_dD.measurable.mul (hzm.mul (hvm.comp hzm))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have h1 := hz1 q ⟨hq.1.le, hq.2⟩
    have h2 := hv (zf q)
    have h3 : |G q| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg h1.1 (ha0.le.trans h2.1))]
      exact mul_le_one₀ (h1.2.trans hq.2) (ha0.le.trans h2.1) h2.2
    rw [norm_mul, Real.norm_eq_abs (G q)]
    exact (mul_le_of_le_one_right (norm_nonneg _) h3).trans (hC q ⟨hq.1.le, hq.2⟩)
  -- the integrand and its three bounds
  set Ψ : ℝ → ℝ := fun q => lam * (D n k q * v q) - dD n k q * G q
  have iΨ : IntervalIntegrable Ψ volume 0 1 := (iD.const_mul lam).sub iG
  have hloss : lam * Bench n k F - n * ∫ q in (0 : ℝ)..1, dD n k q * G q = n * ∫ q in (0 : ℝ)..1, Ψ q := by
    rw [hBench, intervalIntegral.integral_sub (iD.const_mul lam) iG, intervalIntegral.integral_const_mul]; ring
  set p := min 1 (ζ / a)
  have hpp : p₀ ≤ p := le_min hp0.2.le ((le_div_iff₀ ha0).2 (by linarith))
  have hp1 : p ≤ 1 := min_le_left _ _
  have hζp : ζ ≤ p := hζ1.trans hpp
  have idD : ∀ x y, IntervalIntegrable (fun q => ε * dD n k q) volume x y := fun x y =>
    (continuous_dD.const_mul ε).intervalIntegrable _ _
  have factor : ∀ q, 0 < q → Ψ q = lam * (D n k q / q) * (q * v q) - dD n k q * G q := fun q hq => by
    simp only [Ψ]; field_simp
  have i1 := iΨ.mono_set (show Set.uIcc 0 ζ ⊆ Set.uIcc 0 1 by
    rw [Set.uIcc_of_le hζpos.le, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl (hζp.trans hp1))
  have i2 := iΨ.mono_set (show Set.uIcc ζ p ⊆ Set.uIcc 0 1 by
    rw [Set.uIcc_of_le hζp, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc hζpos.le hp1)
  have i3 := iΨ.mono_set (show Set.uIcc p 1 ⊆ Set.uIcc 0 1 by
    rw [Set.uIcc_of_le hp1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc (hζpos.le.trans hζp) le_rfl)
  have hcb : Continuous fun q => lam * D n k q - q * dD n k q :=
    (continuous_D.const_mul _).sub (continuous_id.mul continuous_dD)
  have hcT : IntervalIntegrable (fun q => ζ * (lam * (D n k q / q) - dD n k q)) volume ζ p := by
    refine ContinuousOn.intervalIntegrable fun q hq => ?_
    rw [Set.uIcc_of_le hζp] at hq
    have : q ≠ 0 := (hζpos.trans_le hq.1).ne'
    exact (continuousAt_const.mul ((continuous_const.continuousAt.mul (continuous_D.continuousAt.div continuousAt_id this)).sub
      continuous_dD.continuousAt)).continuousWithinAt
  have low : ∀ q ∈ Set.Ioc 0 p₀, ∀ y, q * v q ≤ y → Ψ q ≤ y * (lam * (D n k q / q) - dD n k q) + ε * dD n k q := by
    intro q hq y hy
    have hq1 : q ≤ 1 := hq.2.trans hp0.2.le
    have h1 := mul_le_mul_of_nonneg_right hy (Theta'_nonneg hk hkn hlam hq.1 hq.2)
    have h2 := mul_nonneg hε.le (dD_nonneg (n := n) (k := k) hq.1.le hq1)
    rw [factor q hq.1, hG1 q hq.2]; linarith
  have high : ∀ q ∈ Set.Ioo p₀ 1, ∀ y, y ≤ max ζ (q * v q) →
      Ψ q ≤ y * (lam * (D n k q / q) - dD n k q) + ε * dD n k q := by
    intro q hq y hy
    have hq0 := hp0.1.trans hq.1
    have h1 := mul_le_mul_of_nonpos_right hy (Theta'_neg hk hkn hlam hq.1 hq.2).le
    have h2 := mul_le_mul_of_nonneg_left (hG2 q hq.1) (dD_nonneg (n := n) (k := k) hq0.le hq.2.le)
    have h3 : 0 ≤ lam * (D n k q / q) := mul_nonneg hlam.le (div_nonneg (D_nonneg hq0.le hq.2.le) hq0.le)
    have h4 := mul_le_mul_of_nonneg_left (le_max_right ζ (q * v q)) h3
    rw [factor q hq0]; linarith
  have b1 : ∫ q in (0 : ℝ)..ζ, Ψ q ≤ ∫ q in (0 : ℝ)..ζ, ((lam * D n k q - q * dD n k q) + ε * dD n k q) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hζpos.le i1 ((hcb.intervalIntegrable _ _).add (idD _ _)) fun q hq => ?_
    have := low q ⟨hq.1, hq.2.le.trans hζ1⟩ q (mul_le_of_le_one_right hq.1.le (hv q).2)
    have e : q * (lam * (D n k q / q) - dD n k q) = lam * D n k q - q * dD n k q := by
      have := hq.1.ne'; field_simp
    rwa [e] at this
  have b2 : ∫ q in ζ..p, Ψ q ≤ ∫ q in ζ..p, (ζ * (lam * (D n k q / q) - dD n k q) + ε * dD n k q) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hζp i2 (hcT.add (idD _ _)) fun q hq => ?_
    rcases le_or_gt q p₀ with h | h
    · exact low q ⟨hζpos.trans hq.1, h⟩ ζ (hζle q ⟨(hζpos.trans hq.1).le, h⟩)
    · exact high q ⟨h, hq.2.trans_le hp1⟩ ζ (le_max_left _ _)
  have b3 : ∫ q in p..1, Ψ q ≤ ∫ q in p..1, (a * (lam * D n k q - q * dD n k q) + ε * dD n k q) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hp1 i3
      (((hcb.const_mul a).intervalIntegrable _ _).add (idD _ _)) fun q hq => ?_
    have hq0 : 0 < q := (hζpos.trans_le hζp).trans hq.1
    have := high q ⟨hpp.trans_lt hq.1, hq.2⟩ (a * q) (le_trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hv q).1 hq0.le) (le_max_right _ _))
    have e : a * q * (lam * (D n k q / q) - dD n k q) = a * (lam * D n k q - q * dD n k q) := by
      field_simp
    rwa [e] at this
  rw [intervalIntegral.integral_add (hcb.intervalIntegrable _ _) (idD _ _)] at b1
  rw [intervalIntegral.integral_add hcT (idD _ _)] at b2
  rw [intervalIntegral.integral_add ((hcb.const_mul a).intervalIntegrable _ _) (idD _ _)] at b3
  obtain ⟨c1, c2, c3⟩ := phi_integrals (a := a) hk hkn hlam hζpos hζp hp1
  have c4 := phi_closed hk hkn hlam ha0 hζpos hζp
  have t1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have t2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
  have t3 := intervalIntegral.integral_add_adjacent_intervals (idD 0 ζ) (idD ζ p)
  have t4 := intervalIntegral.integral_add_adjacent_intervals (idD 0 p) (idD p 1)
  have t5 : ∫ q in (0 : ℝ)..1, ε * dD n k q = ε := by
    rw [intervalIntegral.integral_const_mul, integral_dD hk hkn, D_zero hk, mul_one]
  have h1 : ∫ q in (0 : ℝ)..1, Ψ q ≤ (∫ q in (0 : ℝ)..ζ, (lam * D n k q - q * dD n k q)) +
      (∫ q in ζ..p, ζ * (lam * (D n k q / q) - dD n k q)) +
      (∫ q in p..1, a * (lam * D n k q - q * dD n k q)) + ε := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hn
  rw [← hloss] at h2
  simp only [mul_add] at h2
  rw [c1, c2, c3] at h2
  change lam * Bench n k F - (PhiS n k lam a ζ + n * ε) ≤ n * ∫ q in (0 : ℝ)..1, dD n k q * G q
  linarith

/-! ### A strict comparison -/

omit hk hkn hlam ha0 ha1 in
/-- A function with positive derivative takes larger values just to the right. -/
theorem exists_gt_right {f : ℝ → ℝ} {f' x y : ℝ} (hf : HasDerivAt f f' x) (h : 0 < f') (hxy : x < y) :
    ∃ z ∈ Set.Ioo x y, f x < f z := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono x (fun z hz => ne_of_gt hz : Ioi x ⊆ {x}ᶜ))
  obtain ⟨z, hz, hz1⟩ := ((h1.eventually (lt_mem_nhds h)).and (Ioo_mem_nhdsGT hxy)).exists
  refine ⟨z, hz1, ?_⟩
  rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hz1.1)] at hz; linarith

omit hk hkn hlam ha0 ha1 in
/-- A function with negative derivative takes larger values just to the left. -/
theorem exists_gt_left {f : ℝ → ℝ} {f' x y : ℝ} (hf : HasDerivAt f f' x) (h : f' < 0) (hxy : y < x) :
    ∃ z ∈ Set.Ioo y x, f x < f z := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono x (fun z hz => ne_of_lt hz : Iio x ⊆ {x}ᶜ))
  obtain ⟨z, hz, hz1⟩ := ((h1.eventually (gt_mem_nhds h)).and (Ioo_mem_nhdsLT hxy)).exists
  refine ⟨z, hz1, ?_⟩
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.2 hz1.2)] at hz; linarith

/-- The no-reserve loss at `F_{p,z/p}`. -/
noncomputable def PsiG (n k : ℕ) (lam a z p : ℝ) : ℝ :=
  lam * Wd n k a z p - A n k z - n * D n k p * (a * gg n k p - z)

omit hlam ha1 in
theorem PsiG_at (hz0 : 0 < z) (hz : z < a) : PsiG n k lam a z (z / a) = PhiS n k lam a z := by
  have hp0 : 0 < z / a := div_pos hz0 ha0
  have hp1 : z / a < 1 := (div_lt_one ha0).2 hz
  have hD := (D_pos (n := n) hk hp0.le hp1).ne'
  have hz' : z = a * (z / a) := (mul_div_cancel₀ _ ha0.ne').symm
  have hL := n_mul_L (n := n) (k := k) hkn.le (by omega) (z / a)
  unfold PhiS
  rw [min_eq_right hp1.le]
  set p := z / a
  unfold PsiG Wd EE W gg
  have e : (n : ℝ) * D n k p * (a * (p + L n k p / D n k p) - z) = n * D n k p * (a * p - z) + a * (n * L n k p) := by
    field_simp; ring
  have e2 : (n : ℝ) * a * L n k p = a * (n * L n k p) := by ring
  rw [e, e2, hL, ← hz', sub_self, mul_zero, zero_add]
  linear_combination -(lam * n * I n k p) * hz'

omit ha1 in
theorem PsiG_strictAnti (hz0 : 0 < z) (hz : z < a) :
    StrictAntiOn (PsiG n k lam a z) (Set.Icc (pZero n k lam) (z / a)) := by
  have hp0 := (pZero_spec hk hkn hlam).1
  have hp1 : z / a < 1 := (div_lt_one ha0).2 hz
  have hder : ∀ q ∈ Set.Icc (pZero n k lam) (z / a), HasDerivAt (PsiG n k lam a z)
      (n * (z - a * q) * (lam * (D n k q / q) - dD n k q)) q := fun q hq => by
    have hq0 := hp0.1.trans_le hq.1
    have hq1 := hq.2.trans_lt hp1
    have hev : PsiG n k lam a z =ᶠ[𝓝 q] fun q => lam * Wd n k a z q - A n k z -
        n * (a * (q * D n k q + L n k q) - z * D n k q) := by
      filter_upwards [Ioo_mem_nhds hq0 hq1] with t ht
      have hD := (D_pos (n := n) hk ht.1.le ht.2).ne'
      unfold PsiG gg; field_simp
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hL := hasDerivAt_L (n := n) (k := k) q
    have hD := hasDerivAt_D (n := n) hk q
    have hI := hasDerivAt_I (n := n) (k := k) hq0
    have hW : HasDerivAt (fun q => Wd n k a z q) (n * a * (-D n k q) + n * z * (D n k q / q)) q := by
      unfold Wd
      refine (((hL.const_mul ((n : ℝ) * a)).const_add (A n k z)).add
        ((hI.const_sub (I n k z)).const_mul ((n : ℝ) * z))).congr_deriv ?_
      ring
    refine (((hW.const_mul lam).sub_const (A n k z)).sub
      (((((hasDerivAt_id q).mul hD).add hL).const_mul a).sub (hD.const_mul z) |>.const_mul (n : ℝ))).congr_deriv ?_
    simp only [id]; field_simp; ring
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun q hq => (hder q hq).continuousAt.continuousWithinAt)
    fun q hq => ?_
  rw [interior_Icc] at hq
  rw [(hder q ⟨hq.1.le, hq.2.le⟩).deriv]
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 0 < z - a * q := by have := (lt_div_iff₀ ha0).1 hq.2; linarith
  exact mul_neg_of_pos_of_neg (mul_pos hn h1) (Theta'_neg hk hkn hlam hq.1 (hq.2.trans hp1))

/-- For interior `z` the standard value strictly exceeds `Φ(z)`. -/
theorem PhiS_lt_std (hzl : a * pZero n k lam < z) (hzd : z < a) (hzp : z < pZero n k lam) :
    ((PhiS n k lam a z : ℝ) : EReal) < value lam (standard n k a 1) := by
  have hp0 := (pZero_spec hk hkn hlam).1
  have hz0 : 0 < z := (mul_pos ha0 hp0.1).trans hzl
  have hp1 : z / a < 1 := (div_lt_one ha0).2 hzd
  have hpp : pZero n k lam < z / a := (lt_div_iff₀ ha0).2 (by linarith)
  have hg : Tendsto (fun p' => a * gj n k (k - 1) p') (𝓝[<] (z / a)) (𝓝 (a * gj n k (k - 1) (z / a))) := by
    have : Continuous fun p' => a * gj n k (k - 1) p' := by unfold gj; fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgz : z < a * gj n k (k - 1) (z / a) := by
    have := mul_lt_mul_of_pos_left (lt_gj_last hk hkn hp1) ha0
    rwa [mul_div_cancel₀ _ ha0.ne'] at this
  obtain ⟨p', h1, h2⟩ := ((hg.eventually (lt_mem_nhds hgz)).and (Ioo_mem_nhdsLT hpp)).exists
  have hp'0 : 0 < p' := hp0.1.trans h2.1
  have hp'1 : p' < 1 := h2.2.trans hp1
  have hps : p' * (z / p') = z := mul_div_cancel₀ _ hp'0.ne'
  have has : a < z / p' := by rw [lt_div_iff₀ hp'0]; have := (lt_div_iff₀ ha0).1 h2.2; linarith
  have hs1 : z / p' ≤ 1 := (div_le_one hp'0).2 (hzp.trans h2.1).le
  have hst : stdLower n k lam a p' (z / p') = PsiG n k lam a z p' := by
    rw [stdLower_eq hk hkn.le hp'0.le hp'1, hps]; · rfl
    intro j hj
    rw [hps]
    refine h1.le.trans (mul_le_mul_of_nonneg_left ?_ ha0.le)
    rcases (Nat.le_sub_one_of_lt hj).eq_or_lt with h3 | h3
    · rw [h3]
    · exact (gj_strictAnti hkn hp'1 h3 (by omega)).le
  have h3 : PhiS n k lam a z < stdLower n k lam a p' (z / p') := by
    rw [hst, ← PsiG_at hk hkn ha0 hz0 hzd]
    exact PsiG_strictAnti hk hkn hlam ha0 hz0 hzd ⟨h2.1.le, h2.2.le⟩ ⟨hpp.le, le_rfl⟩ h2.2
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 h3) (le_iInf₂ fun M hM =>
    lemma4 hk hkn.le hlam.le ha0.le hp'0 hp'1.le has hs1 hM)

/-- The maximum of `Φ` is attained strictly inside. -/
theorem PhiS_max (hr : aLow n k lam < a) : ∃ z₀, a * pZero n k lam < z₀ ∧ z₀ < a ∧ z₀ < pZero n k lam ∧
    ∀ z ∈ Set.Icc (a * pZero n k lam) (pZero n k lam), PhiS n k lam a z ≤ PhiS n k lam a z₀ := by
  have hp0 := (pZero_spec hk hkn hlam).1
  set p₀ := pZero n k lam
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set m := min a p₀
  have hm0 : 0 < m := lt_min ha0 hp0.1
  have hl0 : 0 < a * p₀ := mul_pos ha0 hp0.1
  have hlm : a * p₀ < m := lt_min (mul_lt_of_lt_one_right ha0 hp0.2) (mul_lt_of_lt_one_left hp0.1 ha1)
  set P : ℝ → ℝ := fun z => EE n k lam z - a * EE n k lam (z / a) + a * (k * (lam - 1))
  have hP : ∀ z, 0 < z → HasDerivAt P (n * (Theta n k lam (z / a) - Theta n k lam z)) z := fun z hz => by
    have h1 := (hasDerivAt_EE (n := n) (k := k) (lam := lam) (div_pos hz ha0)).comp z ((hasDerivAt_id z).div_const a)
    refine ((((hasDerivAt_EE hz)).sub (h1.const_mul a)).add_const (a * (k * (lam - 1)))).congr_deriv ?_
    field_simp; ring
  have hPP : ∀ z ≤ a, PhiS n k lam a z = P z := fun z hz => by
    unfold PhiS; rw [min_eq_right ((div_le_one ha0).2 hz)]
  obtain ⟨z₀, hz₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hlm.le)
    (fun z hz => (hP z (hl0.trans_le hz.1)).continuousAt.continuousWithinAt :
      ContinuousOn P (Set.Icc (a * p₀) m))
  have hT1 : Theta n k lam 1 = 0 := by unfold Theta; rw [D_one hkn, I_one]; ring
  have hTm : Theta n k lam (m / a) < Theta n k lam m := by
    rcases le_or_gt a p₀ with h1 | h1
    · have hmd : m = a := min_eq_left h1
      rw [hmd, div_self ha0.ne', hT1]
      exact (Theta_pos_iff hk hkn hlam ⟨ha0, ha1⟩).2 hr
    · have hmp : m = p₀ := min_eq_right h1.le
      rw [hmp]
      exact Theta_lt_pZero hk hkn hlam (div_pos hp0.1 ha0) ((div_le_one ha0).2 h1.le)
        (ne_of_gt ((lt_div_iff₀ ha0).2 (mul_lt_of_lt_one_right hp0.1 ha1)))
  have hzl : a * p₀ < z₀ := by
    refine lt_of_le_of_ne hz₀.1 fun h => ?_
    have h1 : 0 < n * (Theta n k lam (a * p₀ / a) - Theta n k lam (a * p₀)) := by
      rw [mul_div_cancel_left₀ _ ha0.ne']
      exact mul_pos hn (sub_pos.2 (Theta_lt_pZero hk hkn hlam hl0 (hlm.le.trans ((min_le_left _ _).trans ha1.le))
        (ne_of_lt (mul_lt_of_lt_one_left hp0.1 ha1))))
    obtain ⟨y, hy, hy1⟩ := exists_gt_right (hP (a * p₀) hl0) h1 hlm
    have := hmax ⟨hy.1.le, hy.2.le⟩
    rw [← h] at this
    exact not_le.2 hy1 this
  have hzm : z₀ < m := by
    refine lt_of_le_of_ne hz₀.2 fun h => ?_
    have h1 : n * (Theta n k lam (m / a) - Theta n k lam m) < 0 := mul_neg_of_pos_of_neg hn (sub_neg.2 hTm)
    obtain ⟨y, hy, hy1⟩ := exists_gt_left (hP _ hm0) h1 hlm
    have := hmax ⟨hy.1.le, hy.2.le⟩
    rw [h] at this
    exact not_le.2 hy1 this
  refine ⟨z₀, hzl, hzm.trans_le (min_le_left _ _), hzm.trans_le (min_le_right _ _), fun z hz => ?_⟩
  rw [hPP z₀ (hzm.le.trans (min_le_left _ _))]
  rcases le_or_gt z a with h | h
  · rw [hPP z h]; exact hmax ⟨hz.1, le_min h hz.2⟩
  · have hmd : m = a := min_eq_left (h.le.trans hz.2)
    have h1 : PhiS n k lam a z ≤ PhiS n k lam a a := by
      unfold PhiS
      rw [min_eq_left ((one_le_div ha0).2 h.le), div_self ha0.ne', min_self]
      have h2 : AntitoneOn (EE n k lam) (Set.Icc a p₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun q hq => (hasDerivAt_EE (ha0.trans_le hq.1)).continuousAt.continuousWithinAt)
          (fun q hq => (hasDerivAt_EE (ha0.trans_le (interior_subset hq).1)).differentiableAt.differentiableWithinAt)
          fun q hq => ?_
        rw [interior_Icc] at hq
        rw [(hasDerivAt_EE (ha0.trans hq.1)).deriv, neg_nonpos]
        exact mul_nonneg hn.le ((Theta_pos_iff hk hkn hlam ⟨ha0.trans hq.1, hq.2.trans hp0.2⟩).2 (hr.trans hq.1)).le
      have := h2 ⟨le_rfl, h.le.trans hz.2⟩ ⟨h.le, hz.2⟩ h.le
      linarith
    refine h1.trans ?_
    rw [hPP a le_rfl]
    exact hmax ⟨(mul_lt_of_lt_one_right ha0 hp0.2).le, hmd.ge⟩

end

/-- The value when nature chooses the law first. -/
noncomputable def revValue (lam : ℝ) {n k : ℕ} {a b : ℝ} (𝓒 : Set (Mechanism n k a b)) : EReal :=
  ⨆ F ∈ Laws a b, ⨅ M ∈ 𝓒, loss lam M F

theorem revValue_le (𝓒 : Set (Mechanism n k a 1)) : revValue lam 𝓒 ≤ value lam 𝓒 :=
  iSup₂_le fun F hF => le_iInf₂ fun M hM =>
    (iInf₂_le (f := fun M _ => loss lam M F) M hM).trans (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam M F) F hF)

/-- **Proposition 4 (no saddle point).** For standard mechanisms, the values of the two orders of play differ if and only if
`a` is above the lower cutoff `aLow`. `no_saddle_point` draws the conclusion about saddle points. -/
theorem proposition4 (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (aLow n k lam < a → revValue lam (standard n k a 1) < value lam (standard n k a 1)) ∧
    (a ≤ aLow n k lam → revValue lam (standard n k a 1) = value lam (standard n k a 1)) := by
  constructor
  · intro hr
    have ha0' : 0 < a := (aLow_spec hk hkn hlam).1.1.trans hr
    obtain ⟨z₀, h1, h2, h3, h4⟩ := PhiS_max hk hkn hlam ha0' ha1 hr
    refine lt_of_le_of_lt (iSup₂_le fun F hF => ?_) (PhiS_lt_std hk hkn hlam ha0' ha1 h1 h2 h3)
    obtain ⟨z, hz, h5⟩ := known_loss hk hkn hlam ha0' ha1 hF
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    rw [EReal.coe_lt_coe_iff] at hr1
    refine le_trans ?_ hr2.le
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨M, -, hM, hl⟩ := h5 ((r - PhiS n k lam a z₀) / n) (div_pos (sub_pos.2 hr1) hn)
    refine (iInf₂_le (f := fun M _ => loss lam M F) M.toMechanism hM).trans (hl.trans (EReal.coe_le_coe_iff.2 ?_))
    rw [mul_div_cancel₀ _ hn.ne']; linarith [h4 z hz]
  · intro hr
    refine le_antisymm (revValue_le _) ?_
    obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam ha1
    have h1 := theorem1 hk hkn hlam ha0 ha1 hS
    rw [← (std_low hk hkn hlam ha0 ha1 hr).1, value_univ hk hkn hlam ha0 ha1]
    exact le_trans (le_iInf₂ fun M _ => h1.2.2.2.2.1 M)
      (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => ⨅ M ∈ standard n k a 1, loss lam M F) (Fstar n k lam a)
        (theorem1_law hk hkn hlam ha1).1)

end RMUA
