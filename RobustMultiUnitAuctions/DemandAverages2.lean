import RobustMultiUnitAuctions.DemandAverages

/-!
# Lemma 2 for the averaged primitives (Appendix A.3)

`HP1` is the limit of `H_P` at one. It is positive exactly if `⌊k/d⌋+1=n` and `k` is not a multiple of `d`.
-/

namespace RMUA.Dem
open Finset MeasureTheory Set Filter Topology

variable (P : Par)

theorem Ddiv_continuousOn : ContinuousOn (fun z => D P z / z) (Ioi 0) :=
  (continuous_D P).continuousOn.div continuousOn_id fun _ hz => (ne_of_gt hz)

theorem Ddiv_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun z => D P z / z) volume a b :=
  ((Ddiv_continuousOn P).mono fun _ hz => (lt_min ha hb).trans_le hz.1).intervalIntegrable

theorem L_eq_int (q : ℝ) : L P q = ∫ z in q..1, D P z := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q) (b := 1) (f := fun z => -L P z)
    (f' := D P) (fun z _ => by simpa using (hasDerivAt_L P z).neg)
    ((continuous_D P).intervalIntegrable _ _)
  rw [this]; simp only [L_one]; ring

theorem I_eq_int {q : ℝ} (hq : 0 < q) : I P q = ∫ z in q..1, D P z / z := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q) (b := 1) (f := fun z => -I P z)
    (f' := fun z => D P z / z)
    (fun z hz => by simpa using (hasDerivAt_I P ((lt_min hq one_pos).trans_le hz.1)).neg)
    (Ddiv_intervalIntegrable P hq one_pos)
  rw [this]; simp only [I_one]; ring

theorem integral_dD_le (q : ℝ) : ∫ z in q..1, dD P z ≤ D P q := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q) (b := 1)
    (f := fun z => -D P z) (f' := dD P)
    (fun z _ => by simpa using (hasDerivAt_D P z).neg) ((continuous_dD P).intervalIntegrable _ _)
  rw [this]; have := D_nonneg P zero_le_one le_rfl; linarith

theorem integral_one_sub_dD (q : ℝ) : ∫ z in q..1, (1 - z) * dD P z = J P q := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q) (b := 1)
    (f := fun z => -J P z) (f' := fun z => (1 - z) * dD P z)
    (fun z _ => by simpa using (hasDerivAt_J P z).neg)
    (((continuous_const.sub continuous_id).mul (continuous_dD P)).intervalIntegrable _ _)
  rw [this]; simp only [J_one]; ring

theorem dD_eq {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : dD P q = h P q * D P q / q := by
  have := (D_pos P h0.le h1).ne'
  unfold h; field_simp

theorem h_mul_D {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : h P q * D P q = q * dD P q :=
  div_mul_cancel₀ _ (D_pos P h0 h1).ne'

theorem h_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < h P q :=
  div_pos (mul_pos h0 (dD_pos P h0 h1)) (D_pos P h0.le h1)

theorem continuousOn_h : ContinuousOn (h P) (Ico 0 1) :=
  (continuous_id.mul (continuous_dD P)).continuousOn.div (continuous_D P).continuousOn
    fun _ hq => (D_pos P hq.1 hq.2).ne'

theorem I_sub_L {q : ℝ} (hq : 0 < q) :
    I P q - L P q = ∫ z in q..1, (1 - z) * (D P z / z) := by
  rw [I_eq_int P hq, L_eq_int, ← intervalIntegral.integral_sub (Ddiv_intervalIntegrable P hq one_pos)
    ((continuous_D P).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun z hz => ?_
  have : 0 < z := (lt_min hq one_pos).trans_le hz.1
  field_simp

theorem h_mul_I_lt {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    h P q * I P q < D P q := by
  refine lt_of_lt_of_le ?_ (integral_dD_le P q)
  rw [I_eq_int P h0, ← intervalIntegral.integral_const_mul]
  have key : ∀ z ∈ Ioo q 1, h P q * (D P z / z) < dD P z := by
    intro z hz
    rw [dD_eq P (h0.trans hz.1) hz.2, mul_div_assoc]
    exact mul_lt_mul_of_pos_right (h_strictMonoOn P ⟨h0.le, h1⟩ ⟨(h0.trans hz.1).le, hz.2⟩ hz.1)
      (div_pos (D_pos P (h0.trans hz.1).le hz.2) (h0.trans hz.1))
  have hend : h P q * (D P 1 / 1) ≤ dD P 1 := by
    have c1 : Tendsto (fun z => h P q * (D P z / z)) (𝓝[<] 1) (𝓝 (h P q * (D P 1 / 1))) :=
      ((((continuous_D P).tendsto 1).div tendsto_id one_ne_zero).const_mul _).mono_left
        nhdsWithin_le_nhds
    have c2 := ((continuous_dD P).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    refine le_of_tendsto_of_tendsto c1 c2 ?_
    filter_upwards [Ioo_mem_nhdsLT h1] with z hz using (key z hz).le
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h1 ?_
    (continuous_dD P).continuousOn ?_ ⟨(q + 1) / 2, ⟨by linarith, by linarith⟩, key _ ⟨by linarith, by linarith⟩⟩
  · exact continuousOn_const.mul ((Ddiv_continuousOn P).mono fun z hz => h0.trans_le hz.1)
  · intro z hz
    rcases hz.2.eq_or_lt with rfl | h2
    · exact hend
    · exact (key z ⟨hz.1, h2⟩).le

theorem h_mul_I_sub_L_lt {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    h P q * (I P q - L P q) < J P q := by
  rw [← integral_one_sub_dD P q, I_sub_L P h0, ← intervalIntegral.integral_const_mul]
  have key : ∀ z ∈ Ioo q 1, h P q * ((1 - z) * (D P z / z)) < (1 - z) * dD P z := by
    intro z hz
    rw [dD_eq P (h0.trans hz.1) hz.2, mul_div_assoc, mul_left_comm]
    refine mul_lt_mul_of_pos_left ?_ (sub_pos.2 hz.2)
    exact mul_lt_mul_of_pos_right (h_strictMonoOn P ⟨h0.le, h1⟩ ⟨(h0.trans hz.1).le, hz.2⟩ hz.1)
      (div_pos (D_pos P (h0.trans hz.1).le hz.2) (h0.trans hz.1))
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h1 ?_
    ((continuous_const.sub continuous_id).mul (continuous_dD P)).continuousOn ?_
    ⟨(q + 1) / 2, ⟨by linarith, by linarith⟩, key _ ⟨by linarith, by linarith⟩⟩
  · exact continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.mul
      ((Ddiv_continuousOn P).mono fun z hz => h0.trans_le hz.1))
  · intro z hz
    rcases hz.2.eq_or_lt with rfl | h2
    · simp
    · exact (key z ⟨hz.1, h2⟩).le

theorem HV_mul_D {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HV P q * D P q = I P q := div_mul_cancel₀ _ (D_pos P h0 h1).ne'

theorem HP_mul_J {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HP P q * J P q = I P q - L P q := div_mul_cancel₀ _ (J_pos P h0 h1).ne'

theorem HV_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < HV P q :=
  div_pos (I_pos P h0 h1) (D_pos P h0.le h1)

theorem HV_lt_inv_h {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HV P q < 1 / h P q := by
  rw [HV, div_lt_div_iff₀ (D_pos P h0.le h1) (h_pos P h0 h1), one_mul, mul_comm]
  exact h_mul_I_lt P h0 h1

theorem HP_lt_inv_h {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HP P q < 1 / h P q := by
  rw [HP, div_lt_div_iff₀ (J_pos P h0.le h1) (h_pos P h0 h1), one_mul, mul_comm]
  exact h_mul_I_sub_L_lt P h0 h1

/-- First equation in (B-4). -/
theorem hasDerivAt_HV {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (HV P) ((h P q * HV P q - 1) / q) q := by
  have hD := D_pos P h0.le h1
  refine ((hasDerivAt_I P h0).div (hasDerivAt_D P q) hD.ne').congr_deriv ?_
  rw [dD_eq P h0 h1, HV]
  field_simp; ring

theorem gam_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < gam P q :=
  div_pos (J_pos P h0 h1) (mul_pos (sub_pos.2 h1) (D_pos P h0 h1))

/-- Second equation in (B-4). -/
theorem hasDerivAt_HP {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (HP P) ((h P q * HP P q - 1) / (q * gam P q)) q := by
  have hD := D_pos P h0.le h1
  have hJ := J_pos P h0.le h1
  have h1q : 1 - q ≠ 0 := (sub_pos.2 h1).ne'
  refine (((hasDerivAt_I P h0).sub (hasDerivAt_L P q)).div (hasDerivAt_J P q) hJ.ne').congr_deriv ?_
  rw [dD_eq P h0 h1, HP, gam]
  simp only [Pi.sub_apply]
  field_simp; ring

theorem HV_strictAntiOn : StrictAntiOn (HV P) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun q hq => (hasDerivAt_HV P hq.1 hq.2).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioo] at hq
  rw [(hasDerivAt_HV P hq.1 hq.2).deriv]
  refine div_neg_of_neg_of_pos ?_ hq.1
  have := HV_lt_inv_h P hq.1 hq.2
  rw [lt_div_iff₀ (h_pos P hq.1 hq.2)] at this
  linarith

theorem HP_strictAntiOn : StrictAntiOn (HP P) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun q hq => (hasDerivAt_HP P hq.1 hq.2).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioo] at hq
  rw [(hasDerivAt_HP P hq.1 hq.2).deriv]
  refine div_neg_of_neg_of_pos ?_ (mul_pos hq.1 (gam_pos P hq.1.le hq.2))
  have := HP_lt_inv_h P hq.1 hq.2
  rw [lt_div_iff₀ (h_pos P hq.1 hq.2)] at this
  linarith

theorem Gam_eq {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Gam P q = I P q - L P q - J P q * HV P q := by
  unfold Gam; rw [mul_sub, mul_comm, HP_mul_J P h0 h1]

theorem hasDerivAt_Gam {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (Gam P) (L P q * ((h P q * HV P q - 1) / q)) q := by
  have e : Gam P =ᶠ[𝓝 q] fun q => I P q - L P q - J P q * HV P q := by
    filter_upwards [Ioo_mem_nhds h0 h1] with z hz using Gam_eq P hz.1.le hz.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  refine (((hasDerivAt_I P h0).sub (hasDerivAt_L P q)).sub
    ((hasDerivAt_J P q).mul (hasDerivAt_HV P h0 h1))).congr_deriv ?_
  have hD := D_pos P h0.le h1
  rw [dD_eq P h0 h1, J_eq]
  field_simp; ring

/-- The limit of `1/h` and of `H_P` at one. It is positive only if `m+1=n` and `θ>0`. -/
noncomputable def HP1 (P : Par) : ℝ :=
  if P.m + 1 = P.n then P.θ / ((1 - P.θ) * (P.n - 1)) else 0

theorem HP1_nonneg : 0 ≤ HP1 P := by
  unfold HP1; split_ifs
  · have : (1 : ℝ) ≤ P.n := by exact_mod_cast hn1 P
    exact div_nonneg P.h0 (mul_nonneg (one_sub_pos P).le (by linarith))
  · exact le_rfl

theorem inv_h_eq (q : ℝ) : 1 / h P q = D P q / (q * dD P q) := by unfold h; rw [one_div_div]

theorem tendsto_inv_h : Tendsto (fun q => 1 / h P q) (𝓝[<] 1) (𝓝 (HP1 P)) := by
  simp only [inv_h_eq]
  by_cases hN : P.m + 1 = P.n
  · have hn : (P.n : ℝ) - 1 = P.m := by rw [← hN]; push_cast; ring
    have hm : (0 : ℝ) < P.m := by exact_mod_cast P.hm
    have e1 : dD P 1 = (1 - P.θ) * P.m := by
      have h1 := q_mul_dD' P.hm P.hmn.le (two_le_n P) 1
      have h2 := q_mul_dD' (hm1 P) P.hmn (two_le_n P) 1
      have h3 : binP (P.n - 1) P.m 1 = 1 := by
        have : P.n - 1 = P.m := by omega
        rw [this]; simp [binP]
      have h4 : binP (P.n - 1) (P.m + 1) 1 = 0 := by
        unfold binP; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [h3] at h1; rw [h4] at h2
      unfold dD avg; linear_combination (1 - P.θ) * h1 + P.θ * h2
    have e2 : D P 1 = P.θ := by
      have h1 := RMUA.D_one P.hmn
      have h2 : RMUA.D P.n (P.m + 1) 1 = 1 := by
        unfold RMUA.D; rw [binE_one, if_pos (by omega)]
      unfold D avg; simp only [h1, h2]; ring
    have h5 : Tendsto (fun q => D P q / (q * dD P q)) (𝓝 1) (𝓝 (D P 1 / (1 * dD P 1))) :=
      ((continuous_D P).tendsto 1).div ((continuous_id.mul (continuous_dD P)).tendsto 1)
        (by change (1 : ℝ) * dD P 1 ≠ 0; rw [e1, one_mul]; exact (mul_pos (one_sub_pos P) hm).ne')
    unfold HP1
    rw [if_pos hN, hn]
    rw [e1, e2, one_mul] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  · have hN' : P.m + 1 < P.n := by have := P.hmn; omega
    obtain ⟨M1, hM1, H1⟩ := RMUA.exists_D_le P.hm P.hmn
    obtain ⟨M2, hM2, H2⟩ := RMUA.exists_D_le (hm1 P) hN'
    unfold HP1; rw [if_neg hN]
    have h1 : Tendsto (fun q : ℝ => (M1 + M2) * (1 - q)) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun q : ℝ => (M1 + M2) * (1 - q)) (𝓝 1) (𝓝 ((M1 + M2) * (1 - 1))) :=
        (Continuous.tendsto (by fun_prop) _)
      simp only [sub_self, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
      exact div_nonneg (D_nonneg P hq.1.le hq.2.le) (mul_nonneg hq.1.le (dD_nonneg P hq.1.le hq.2.le))
    · filter_upwards [Ico_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with q hq
      have q0 : 0 < q := by linarith [hq.1]
      have h1q : 0 < 1 - q := by linarith [hq.2]
      rw [div_le_iff₀ (mul_pos q0 (dD_pos P q0 hq.2))]
      have b1 := H1 q hq.1 hq.2
      have b2 := H2 q hq.1 hq.2
      rw [← RMUA.q_mul_dD P.hm P.hmn] at b1
      rw [← RMUA.q_mul_dD (hm1 P) hN'] at b2
      have p1 := mul_nonneg q0.le (RMUA.dD_nonneg (n := P.n) (k := P.m) q0.le hq.2.le)
      have p2 := mul_nonneg q0.le (RMUA.dD_nonneg (n := P.n) (k := P.m + 1) q0.le hq.2.le)
      have c1 : RMUA.D P.n P.m q ≤ (M1 + M2) * (1 - q) * (q * RMUA.dD P.n P.m q) :=
        b1.trans (by nlinarith [mul_nonneg (mul_nonneg hM2.le h1q.le) p1])
      have c2 : RMUA.D P.n (P.m + 1) q ≤ (M1 + M2) * (1 - q) * (q * RMUA.dD P.n (P.m + 1) q) :=
        b2.trans (by nlinarith [mul_nonneg (mul_nonneg hM1.le h1q.le) p2])
      unfold D dD avg
      nlinarith [mul_le_mul_of_nonneg_left c1 (one_sub_pos P).le, mul_le_mul_of_nonneg_left c2 P.h0]

theorem HP1_le_inv_h {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : HP1 P ≤ 1 / h P q := by
  refine le_of_tendsto (tendsto_inv_h P) ?_
  filter_upwards [Ioo_mem_nhdsLT h1] with z hz
  exact one_div_le_one_div_of_le (h_pos P h0 h1)
    (h_strictMonoOn P ⟨h0.le, h1⟩ ⟨(h0.trans hz.1).le, hz.2⟩ hz.1).le

theorem HP1_le_HP {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : HP1 P ≤ HP P q := by
  rw [HP, le_div_iff₀ (J_pos P h0.le h1), I_sub_L P h0, ← integral_one_sub_dD P q,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h1.le
    ((((continuous_const.sub continuous_id).mul (continuous_dD P)).const_mul _).intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable ?_) fun z hz => ?_
  · rw [uIcc_of_le h1.le]
    exact (continuous_const.sub continuous_id).continuousOn.mul
      ((Ddiv_continuousOn P).mono fun z hz => h0.trans_le hz.1)
  · rcases hz.2.eq_or_lt with rfl | h2
    · simp
    · have z0 := h0.trans_le hz.1
      have := HP1_le_inv_h P z0 h2
      rw [inv_h_eq, le_div_iff₀ (mul_pos z0 (dD_pos P z0 h2))] at this
      have h3 : HP1 P * dD P z ≤ D P z / z := by rw [le_div_iff₀ z0]; linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (sub_pos.2 h2).le]

theorem HP1_lt_HP {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : HP1 P < HP P q :=
  (HP1_le_HP P (q := (q + 1) / 2) (by linarith) (by linarith)).trans_lt
    (HP_strictAntiOn P ⟨h0, h1⟩ ⟨by linarith, by linarith⟩ (by linarith))

theorem tendsto_HP_one : Tendsto (HP P) (𝓝[<] 1) (𝓝 (HP1 P)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_h P) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq using HP1_le_HP P hq.1 hq.2
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
    exact (HP_lt_inv_h P hq.1 hq.2).le

theorem tendsto_HV_one : Tendsto (HV P) (𝓝[<] 1) (𝓝 0) := by
  by_cases h : HP1 P = 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ▸ tendsto_inv_h P) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
      exact (HV_pos P hq.1 hq.2).le
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
      exact (HV_lt_inv_h P hq.1 hq.2).le
  · have hN : P.m + 1 = P.n := by by_contra h1; exact h (by unfold HP1; rw [if_neg h1])
    have hθ : P.θ ≠ 0 := fun h1 => h (by unfold HP1; rw [if_pos hN, h1, zero_div])
    have hD : D P 1 ≠ 0 := by
      have h1 := RMUA.D_one P.hmn
      have h2 : RMUA.D P.n (P.m + 1) 1 = 1 := by
        unfold RMUA.D; rw [binE_one, if_pos (by omega)]
      unfold D avg; simp only [h1, h2]; simpa using hθ
    have := ((hasDerivAt_I P one_pos).continuousAt.tendsto).div ((continuous_D P).tendsto 1) hD
    rw [I_one, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds

theorem tendsto_Gam_one : Tendsto (Gam P) (𝓝[<] 1) (𝓝 0) := by
  have := ((continuous_J P).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  rw [J_one] at this
  simpa using this.mul ((tendsto_HP_one P).sub (tendsto_HV_one P))

theorem Gam_strictAntiOn : StrictAntiOn (Gam P) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun q hq => (hasDerivAt_Gam P hq.1 hq.2).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioo] at hq
  rw [(hasDerivAt_Gam P hq.1 hq.2).deriv]
  refine mul_neg_of_pos_of_neg (L_pos P hq.1.le hq.2) (div_neg_of_neg_of_pos ?_ hq.1)
  have := HV_lt_inv_h P hq.1 hq.2
  rw [lt_div_iff₀ (h_pos P hq.1 hq.2)] at this
  linarith

theorem Gam_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < Gam P q := by
  set z := (q + 1) / 2
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨by simp only [z]; linarith, by simp only [z]; linarith⟩
  have h2 := Gam_strictAntiOn P ⟨h0, h1⟩ hz (by simp only [z]; linarith)
  refine lt_of_le_of_lt ?_ h2
  refine le_of_tendsto (tendsto_Gam_one P) ?_
  filter_upwards [Ioo_mem_nhdsLT hz.2] with y hy
  exact (Gam_strictAntiOn P hz ⟨hz.1.trans hy.1, hy.2⟩ hy.1).le

theorem HV_lt_HP {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HV P q < HP P q := by
  have := Gam_pos P h0 h1
  unfold Gam at this
  linarith [(pos_iff_pos_of_mul_pos this).1 (J_pos P h0.le h1)]

theorem tendsto_I_zero : Tendsto (I P) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((RMUA.tendsto_I_zero (n := P.n) P.hm).const_mul_atTop (one_sub_pos P))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
  have := mul_nonneg P.h0 (RMUA.I_nonneg (n := P.n) (k := P.m + 1) hq.1.le hq.2.le)
  unfold I avg; linarith

theorem tendsto_HV_zero : Tendsto (HV P) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_I_zero P)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
  rw [HV, le_div_iff₀ (D_pos P hq.1.le hq.2)]
  exact mul_le_of_le_one_right (I_nonneg P hq.1.le hq.2.le) (D_le_one P hq.1.le hq.2.le)

theorem tendsto_HP_zero : Tendsto (HP P) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_HV_zero P)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
  exact (HV_lt_HP P hq.1 hq.2).le

theorem continuousOn_HV : ContinuousOn (HV P) (Ioo 0 1) :=
  fun q hq => (hasDerivAt_HV P hq.1 hq.2).continuousAt.continuousWithinAt

theorem continuousOn_HP : ContinuousOn (HP P) (Ioo 0 1) :=
  fun q hq => (hasDerivAt_HP P hq.1 hq.2).continuousAt.continuousWithinAt

end RMUA.Dem
