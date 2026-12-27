import RobustMultiUnitAuctions.LotteryVar

/-!
# Scalar functions of Section 5

`gg` is the function `g` of (13), `Hcap` is the capped conditional average (C-5), and
`pZero` is the solution `π₀` of `h(π₀)=λ`.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a lam p q : ℝ}

/-- `g_j(p)` of (13). -/
noncomputable def gj (n k j : ℕ) (p : ℝ) : ℝ := p + (1 - p) * (((k : ℝ) - j) / ((n : ℝ) - j))
/-- `g(p)=p+L(p)/D(p)`, with `g(1)=1`. -/
noncomputable def gg (n k : ℕ) (p : ℝ) : ℝ := p + L n k p / D n k p

/-- The capped average `H(q;p)`. -/
noncomputable def Hcap (n k : ℕ) (q p : ℝ) : ℝ :=
  if q < p then (I n k q - I n k p + D n k p / h n k p) / D n k q else 1 / h n k p

/-! ### The function `g` -/

/-- Second equality in (13). -/
theorem gg_eq_sum (hk : 1 ≤ k) (hkn : k ≤ n) (h0 : 0 ≤ p) (h1 : p < 1) :
    gg n k p = ∑ j ∈ range k, binP (n - 1) j p / D n k p * gj n k j p := by
  have hD := (D_pos (n := n) hk h0 h1).ne'
  have e : ∀ j, binP (n - 1) j p / D n k p * gj n k j p =
      (p * binP (n - 1) j p + (1 - p) * (binP (n - 1) j p * (((k : ℝ) - j) / ((n : ℝ) - j)))) / D n k p :=
    fun j => by unfold gj; ring
  simp_rw [e]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← D_eq_sum hkn hk, ← L_eq_sum hk hkn, gg]
  field_simp

theorem gg_one (hkn : k < n) : gg n k 1 = 1 := by unfold gg; rw [L_one, D_one hkn]; simp

theorem lt_gg (hk : 1 ≤ k) (h0 : 0 ≤ p) (h1 : p < 1) : p < gg n k p := by
  unfold gg; linarith [div_pos (L_pos (n := n) hk h0 h1) (D_pos (n := n) hk h0 h1)]

theorem gg_lt_one (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 ≤ p) (h1 : p < 1) : gg n k p < 1 := by
  have hD := D_pos (n := n) hk h0 h1
  have hJ := J_pos hk hkn h0 h1
  unfold gg
  have : L n k p / D n k p < 1 - p := by rw [div_lt_iff₀ hD]; unfold J at hJ; linarith
  linarith

theorem hasDerivAt_gg (hk : 1 ≤ k) (h0 : 0 ≤ p) (h1 : p < 1) :
    HasDerivAt (gg n k) (L n k p * dD n k p / D n k p ^ 2) p := by
  have hD := (D_pos (n := n) hk h0 h1).ne'
  refine ((hasDerivAt_id p).add ((hasDerivAt_L p).div (hasDerivAt_D hk p) hD)).congr_deriv ?_
  field_simp; ring

theorem gg_strictMonoOn (hk : 1 ≤ k) (hkn : k < n) : StrictMonoOn (gg n k) (Set.Icc 0 1) := by
  have h : StrictMonoOn (gg n k) (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun q hq => (hasDerivAt_gg hk hq.1 hq.2).continuousAt.continuousWithinAt) fun q hq => ?_
    rw [interior_Ico] at hq
    rw [(hasDerivAt_gg hk hq.1.le hq.2).deriv]
    exact div_pos (mul_pos (L_pos hk hq.1.le hq.2) (dD_pos hk hkn hq.1 hq.2))
      (pow_pos (D_pos hk hq.1.le hq.2) 2)
  intro q hq z hz hqz
  rcases eq_or_lt_of_le hz.2 with h1 | h1
  · rw [h1, gg_one hkn]; exact gg_lt_one hk hkn hq.1 (h1 ▸ hqz)
  · exact h ⟨hq.1, hqz.trans h1⟩ ⟨hz.1, h1⟩ hqz

theorem gg_pos (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < p) (h1 : p ≤ 1) : 0 < gg n k p := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h, gg_one hkn]; exact one_pos
  · exact h0.trans (lt_gg hk h0.le h)

theorem gg_le_one (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 ≤ p) (h1 : p ≤ 1) : gg n k p ≤ 1 := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h, gg_one hkn]
  · exact (gg_lt_one hk hkn h0 h).le

theorem le_gg (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ≤ gg n k p := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h, gg_one hkn]
  · exact (lt_gg hk h0 h).le

theorem tendsto_gg_one (hk : 1 ≤ k) (hkn : k < n) : Tendsto (gg n k) (𝓝[<] 1) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := id) (h := fun _ => (1 : ℝ))
    (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq using (lt_gg hk hq.1.le hq.2).le
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq using
      (gg_lt_one hk hkn hq.1.le hq.2).le

/-! ### The point `π₀` -/

theorem existsUnique_pZero (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    ∃! p, p ∈ Set.Ioo (0 : ℝ) 1 ∧ h n k p = lam := by
  obtain ⟨z, h1, h2⟩ := (((tendsto_h_atTop hk hkn).eventually_gt_atTop lam).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨p, hp, hp1⟩ := intermediate_value_Icc h2.1.le
    ((continuousOn_h (n := n) hk).mono fun t ht => ⟨ht.1, ht.2.trans_lt h2.2⟩)
    ⟨(h_zero (n := n) hk).trans_le hlam.le, h1.le⟩
  have hp0 : 0 < p := by
    rcases eq_or_lt_of_le hp.1 with h3 | h3
    · rw [← h3, h_zero hk] at hp1; exact absurd hp1 hlam.ne
    · exact h3
  refine ⟨p, ⟨⟨hp0, hp.2.trans_lt h2.2⟩, hp1⟩, ?_⟩
  rintro q ⟨hq, hq1⟩
  exact (h_strictMonoOn hk hkn).injOn ⟨hq.1.le, hq.2⟩ ⟨hp0.le, hp.2.trans_lt h2.2⟩ (hq1.trans hp1.symm)

open Classical in
/-- `π₀`, the solution of `h(π₀)=λ`. -/
noncomputable def pZero (n k : ℕ) (lam : ℝ) : ℝ :=
  if H : ∃ p, p ∈ Set.Ioo (0 : ℝ) 1 ∧ h n k p = lam then H.choose else 0

theorem pZero_spec (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    pZero n k lam ∈ Set.Ioo (0 : ℝ) 1 ∧ h n k (pZero n k lam) = lam := by
  have H := (existsUnique_pZero hk hkn hlam).exists
  unfold pZero; rw [dif_pos H]; exact H.choose_spec

theorem aHigh_lt_pZero (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) : aHigh n k lam < pZero n k lam := by
  have h1 := aHigh_spec hk hkn hlam
  have h2 := pZero_spec hk hkn hlam
  rw [← (h_strictMonoOn hk hkn).lt_iff_lt ⟨h1.1.1.le, h1.1.2⟩ ⟨h2.1.1.le, h2.1.2⟩, h2.2]
  have h3 := HP_lt_inv_h hk hkn h1.1.1 h1.1.2
  have h4 := h_pos hk hkn h1.1.1 h1.1.2
  rw [lt_div_iff₀ h4] at h3
  have h5 := mul_lt_mul_of_pos_left h3 hlam
  rw [← mul_assoc, h1.2, one_mul, mul_one] at h5; exact h5

/-- `B(q)=λA(q)-C(q)` is uniquely maximized at `π₀`. -/
theorem B_lt (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hne : q ≠ pZero n k lam) : B n k lam q < B n k lam (pZero n k lam) := by
  have h2 := pZero_spec hk hkn hlam
  have := ell_lt_of_slope_zero (lam := lam) (α := 0) (β := 0) (K := 1) hk hkn le_rfl one_pos h2.1.1 h2.1.2
    (by unfold slope; rw [h2.2]; ring) hq hne
  have e : ∀ q, ell n k lam 0 0 1 q = B n k lam q := fun q => by unfold ell B; ring
  rwa [e, e] at this

theorem B_le (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    B n k lam q ≤ B n k lam (pZero n k lam) := by
  by_cases h : q = pZero n k lam
  · rw [h]
  · exact (B_lt hk hkn hlam hq h).le

theorem B_one (hkn : k < n) : B n k lam 1 = k * (lam - 1) := by
  unfold B; rw [A_one hkn.le, C_one hkn]; ring
theorem B_zero : B n k lam 0 = 0 := by unfold B; rw [A_zero, C_zero]; ring

/-! ### The capped average -/

theorem I_sub_I {z : ℝ} (h0 : 0 < q) (hz : 0 < z) : I n k q - I n k z = ∫ t in q..z, D n k t / t := by
  have := intervalIntegral.integral_add_adjacent_intervals
    (Ddiv_intervalIntegrable (n := n) (k := k) h0 hz) (Ddiv_intervalIntegrable hz one_pos)
  unfold I; linarith

/-- For `q<z` the increment of `D` is `∫ h D/t`, so it lies between `h(q)` and `h(z)` times that of `I`. -/
theorem D_sub_gt (hk : 1 ≤ k) (hkn : k < n) {z : ℝ} (h0 : 0 < q) (hqz : q < z) (hz : z ≤ 1) :
    h n k q * (I n k q - I n k z) < D n k q - D n k z := by
  have hq1 := hqz.trans_le hz
  have e : D n k q - D n k z = ∫ t in q..z, dD n k t := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q) (b := z)
      (f := fun z => -D n k z) (f' := dD n k)
      (fun z _ => by simpa using (hasDerivAt_D (n := n) hk z).neg) (continuous_dD.intervalIntegrable _ _)
    rw [this]; ring
  rw [e, I_sub_I h0 (h0.trans hqz), ← intervalIntegral.integral_const_mul]
  have key : ∀ t ∈ Set.Ioo q z, h n k q * (D n k t / t) < dD n k t := by
    intro t ht
    have ht0 := h0.trans ht.1
    have ht1 := ht.2.trans_le hz
    rw [dD_eq hk hkn ht0 ht1, mul_div_assoc]
    exact mul_lt_mul_of_pos_right (h_strictMonoOn hk hkn ⟨h0.le, hq1⟩ ⟨ht0.le, ht1⟩ ht.1)
      (div_pos (D_pos hk ht0.le ht1) ht0)
  have c1 : ContinuousOn (fun t => h n k q * (D n k t / t)) (Set.Icc q z) :=
    continuousOn_const.mul (Ddiv_continuousOn.mono fun t ht => h0.trans_le ht.1)
  have mid : (q + z) / 2 ∈ Set.Ioo q z := ⟨by linarith, by linarith⟩
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hqz c1
    continuous_dD.continuousOn (fun t ht => ?_) ⟨_, ⟨mid.1.le, mid.2.le⟩, key _ mid⟩
  have hcl : t ∈ closure (Set.Ioo q z) := by
    rw [closure_Ioo hqz.ne]; exact ⟨ht.1.le, ht.2⟩
  exact ContinuousWithinAt.closure_le hcl
    ((c1 t ⟨ht.1.le, ht.2⟩).mono Ioo_subset_Icc_self) continuous_dD.continuousWithinAt
    fun y hy => (key y hy).le

theorem D_sub_lt (hk : 1 ≤ k) (hkn : k < n) {z : ℝ} (h0 : 0 < q) (hqz : q < z) (hz : z < 1) :
    D n k q - D n k z < h n k z * (I n k q - I n k z) := by
  have e : D n k q - D n k z = ∫ t in q..z, dD n k t := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q) (b := z)
      (f := fun z => -D n k z) (f' := dD n k)
      (fun z _ => by simpa using (hasDerivAt_D (n := n) hk z).neg) (continuous_dD.intervalIntegrable _ _)
    rw [this]; ring
  rw [e, I_sub_I h0 (h0.trans hqz), ← intervalIntegral.integral_const_mul]
  have key : ∀ t ∈ Set.Ioo q z, dD n k t < h n k z * (D n k t / t) := by
    intro t ht
    have ht0 := h0.trans ht.1
    have ht1 := ht.2.trans hz
    rw [dD_eq hk hkn ht0 ht1, mul_div_assoc]
    exact mul_lt_mul_of_pos_right (h_strictMonoOn hk hkn ⟨ht0.le, ht1⟩ ⟨(h0.trans hqz).le, hz⟩ ht.2)
      (div_pos (D_pos hk ht0.le ht1) ht0)
  have c1 : ContinuousOn (fun t => h n k z * (D n k t / t)) (Set.Icc q z) :=
    continuousOn_const.mul (Ddiv_continuousOn.mono fun t ht => h0.trans_le ht.1)
  have mid : (q + z) / 2 ∈ Set.Ioo q z := ⟨by linarith, by linarith⟩
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hqz
    continuous_dD.continuousOn c1 (fun t ht => ?_) ⟨_, ⟨mid.1.le, mid.2.le⟩, key _ mid⟩
  have hcl : t ∈ closure (Set.Ioo q z) := by
    rw [closure_Ioo hqz.ne]; exact ⟨ht.1.le, ht.2⟩
  exact ContinuousWithinAt.closure_le hcl continuous_dD.continuousWithinAt
    ((c1 t ⟨ht.1.le, ht.2⟩).mono Ioo_subset_Icc_self) fun y hy => (key y hy).le

/-- The numerator of the capped average. -/
noncomputable def Ncap (n k : ℕ) (q p : ℝ) : ℝ := I n k q - I n k p + D n k p / h n k p

theorem h_mul_Ncap_lt (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (hqp : q < p) (hp : p ≤ 1) :
    h n k q * Ncap n k q p < D n k q := by
  have h1 := D_sub_gt hk hkn h0 hqp hp
  have h2 : h n k q * (D n k p / h n k p) ≤ D n k p := by
    rcases eq_or_lt_of_le hp with h3 | h3
    · rw [h3, D_one hkn]; simp
    · have h4 := h_pos hk hkn (h0.trans hqp) h3
      have h5 := (h_strictMonoOn hk hkn ⟨h0.le, hqp.trans h3⟩ ⟨(h0.trans hqp).le, h3⟩ hqp).le
      rw [mul_div_assoc', div_le_iff₀ h4, mul_comm (D n k p)]
      exact mul_le_mul_of_nonneg_right h5 (D_pos hk (h0.trans hqp).le h3).le
  unfold Ncap; linarith

theorem Ncap_pos (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (hqp : q < p) (hp : p ≤ 1) :
    0 < Ncap n k q p := by
  have h1 := I_strictAntiOn (n := n) hk ⟨h0, hqp.le.trans hp⟩ ⟨h0.trans hqp, hp⟩ hqp
  have h2 : 0 ≤ D n k p / h n k p := div_nonneg (D_nonneg (h0.trans hqp).le hp) (h_nonneg (h0.trans hqp).le hp)
  unfold Ncap; linarith

theorem Hcap_of_lt (hqp : q < p) : Hcap n k q p = Ncap n k q p / D n k q := by
  unfold Hcap; rw [if_pos hqp]; rfl
theorem Hcap_of_ge (hqp : p ≤ q) : Hcap n k q p = 1 / h n k p := by
  unfold Hcap; rw [if_neg (not_lt.2 hqp)]

theorem Hcap_one (hkn : k < n) (h : q < 1) : Hcap n k q 1 = HV n k q := by
  rw [Hcap_of_lt h, Ncap, I_one, D_one hkn, HV]; simp

/-- One formula valid on both branches. -/
theorem Hcap_eq_min (hk : 1 ≤ k) (h0 : 0 ≤ p) (h1 : p < 1) :
    Hcap n k q p = Ncap n k (min q p) p / D n k (min q p) := by
  rcases lt_or_ge q p with h | h
  · rw [Hcap_of_lt h, min_eq_left h.le]
  · rw [Hcap_of_ge h, min_eq_right h, Ncap, sub_self, zero_add]
    have := (D_pos (n := n) hk h0 h1).ne'
    field_simp

theorem h_mul_Hcap_lt (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (hqp : q < p) (hp : p ≤ 1) :
    h n k q * Hcap n k q p < 1 := by
  rw [Hcap_of_lt hqp, mul_div_assoc', div_lt_one (D_pos hk h0.le (hqp.trans_le hp))]
  exact h_mul_Ncap_lt hk hkn h0 hqp hp

theorem Hcap_pos (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (hqp : q < p) (hp : p ≤ 1) :
    0 < Hcap n k q p := by
  rw [Hcap_of_lt hqp]
  exact div_pos (Ncap_pos hk hkn h0 hqp hp) (D_pos hk h0.le (hqp.trans_le hp))

/-- `H(q;p) > 1/h(p)` strictly below the cap. -/
theorem inv_h_lt_Hcap (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (hqp : q < p) (hp : p ≤ 1) :
    1 / h n k p < Hcap n k q p := by
  rcases eq_or_lt_of_le hp with h3 | h3
  · have : h n k p = 0 := by rw [h3]; unfold h; rw [D_one hkn]; simp
    rw [this, div_zero]; exact Hcap_pos hk hkn h0 hqp hp
  · have h1 := D_sub_lt hk hkn h0 hqp h3
    have h4 := h_pos hk hkn (h0.trans hqp) h3
    rw [Hcap_of_lt hqp, div_lt_div_iff₀ h4 (D_pos hk h0.le (hqp.trans h3)), one_mul, Ncap]
    have : (I n k q - I n k p + D n k p / h n k p) * h n k p =
        h n k p * (I n k q - I n k p) + D n k p := by field_simp
    rw [this]; linarith

/-- `H(·;p)` decreases strictly below `p`. -/
theorem Hcap_strictAnti_left (hk : 1 ≤ k) (hkn : k < n) {z : ℝ} (h0 : 0 < q) (hqz : q < z)
    (hqp : q < p) (hp : p ≤ 1) : Hcap n k z p < Hcap n k q p := by
  rcases lt_or_ge z p with hzp | hzp
  · have hz1 := hzp.trans_le hp
    rw [Hcap_of_lt hqp, Hcap_of_lt hzp, div_lt_div_iff₀ (D_pos hk (h0.trans hqz).le hz1)
      (D_pos hk h0.le (hqz.trans hz1))]
    have h1 := D_sub_lt hk hkn h0 hqz hz1
    have h2 := h_mul_Ncap_lt hk hkn (h0.trans hqz) hzp hp
    have h3 := Ncap_pos hk hkn (h0.trans hqz) hzp hp
    have h4 : 0 < I n k q - I n k z :=
      sub_pos.2 (I_strictAntiOn hk ⟨h0, (hqz.trans hz1).le⟩ ⟨h0.trans hqz, hz1.le⟩ hqz)
    have e : Ncap n k q p = Ncap n k z p + (I n k q - I n k z) := by unfold Ncap; ring
    rw [e]
    nlinarith [mul_lt_mul_of_pos_left h1 h3, mul_lt_mul_of_pos_right h2 h4]
  · rw [Hcap_of_ge hzp]; exact inv_h_lt_Hcap hk hkn h0 hqp hp

theorem Hcap_antitone_left (hk : 1 ≤ k) (hkn : k < n) {z : ℝ} (h0 : 0 < q) (hqz : q ≤ z)
    (hp : p ≤ 1) : Hcap n k z p ≤ Hcap n k q p := by
  rcases eq_or_lt_of_le hqz with h | h
  · rw [h]
  rcases lt_or_ge q p with h1 | h1
  · exact (Hcap_strictAnti_left hk hkn h0 h h1 hp).le
  · rw [Hcap_of_ge h1, Hcap_of_ge (h1.trans hqz)]

/-- `H(q;·)` decreases strictly for fixed `0<q<1`. -/
theorem Hcap_strictAnti_right (hk : 1 ≤ k) (hkn : k < n) {p' : ℝ} (h0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hpp : p < p') (hp' : p' ≤ 1) : Hcap n k q p' < Hcap n k q p := by
  have hp1 := hpp.trans_le hp'
  have hhp := h_pos hk hkn hp0 hp1
  rcases lt_or_ge q p with h1 | h1
  · rw [Hcap_of_lt h1, Hcap_of_lt (h1.trans hpp)]
    refine div_lt_div_of_pos_right ?_ (D_pos hk h0.le hq1)
    have h2 := h_mul_Ncap_lt hk hkn hp0 hpp hp'
    have e : Ncap n k q p' = I n k q - I n k p + Ncap n k p p' := by unfold Ncap; ring
    rw [e]
    have e2 : Ncap n k q p = I n k q - I n k p + D n k p / h n k p := rfl
    have : Ncap n k p p' < D n k p / h n k p := by rw [lt_div_iff₀ hhp, mul_comm]; exact h2
    linarith
  · rcases lt_or_ge q p' with h2 | h2
    · rw [Hcap_of_ge h1]
      have h3 := h_mul_Hcap_lt hk hkn h0 h2 hp'
      have h4 := (h_strictMonoOn hk hkn).monotoneOn ⟨hp0.le, hp1⟩ ⟨h0.le, hq1⟩ h1
      rw [lt_div_iff₀ hhp, mul_comm]
      exact (mul_le_mul_of_nonneg_right h4 (Hcap_pos hk hkn h0 h2 hp').le).trans_lt h3
    · rw [Hcap_of_ge h1, Hcap_of_ge h2]
      have h3 := h2.trans_lt hq1
      exact one_div_lt_one_div_of_lt hhp
        (h_strictMonoOn hk hkn ⟨hp0.le, hp1⟩ ⟨(hp0.trans hpp).le, h3⟩ hpp)

/-- Equation (C-5): `H(q;p)` is the average of `1/h(min(Q,p))` conditional on `Q>q`, where `Q`
has density `-D'` and survival function `D`. -/
theorem Hcap_eq_average (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp : p < 1) :
    Hcap n k q p = (∫ z in q..1, 1 / h n k (min z p) * dD n k z) / D n k q := by
  have hD := D_pos (n := n) hk h0.le hq1
  -- above the cap
  have hi : ∀ s ∈ Set.Icc p 1, ∫ z in s..1, 1 / h n k (min z p) * dD n k z = D n k s / h n k p := by
    intro s hs
    rw [intervalIntegral.integral_congr (g := fun z => 1 / h n k p * dD n k z) (fun z hz => by
      rw [uIcc_of_le hs.2] at hz; beta_reduce; rw [min_eq_right (hs.1.trans hz.1)]),
      intervalIntegral.integral_const_mul, integral_dD hk hkn]; ring
  rcases lt_or_ge q p with h1 | h1
  · rw [Hcap_of_lt h1]
    congr 1
    have hc : ContinuousOn (fun z => 1 / h n k (min z p) * dD n k z) (Set.Icc q 1) := by
      refine ContinuousOn.mul (continuousOn_const.div ((continuousOn_h hk).comp
        (by fun_prop) fun z hz => ?_) fun z hz => ?_) continuous_dD.continuousOn
      · exact ⟨le_min (h0.le.trans hz.1) hp0.le, (min_le_right _ _).trans_lt hp⟩
      · exact (h_pos hk hkn (lt_min (h0.trans_le hz.1) hp0) ((min_le_right _ _).trans_lt hp)).ne'
    have i1 : IntervalIntegrable (fun z => 1 / h n k (min z p) * dD n k z) volume q p :=
      (hc.mono (by rw [uIcc_of_le h1.le]; exact Set.Icc_subset_Icc_right hp.le)).intervalIntegrable
    have i2 : IntervalIntegrable (fun z => 1 / h n k (min z p) * dD n k z) volume p 1 :=
      (hc.mono (by rw [uIcc_of_le hp.le]; exact Set.Icc_subset_Icc_left h1.le)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, hi p ⟨le_rfl, hp.le⟩, Ncap,
      I_sub_I h0 hp0]
    congr 1
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le h1.le] at hz
    have hz0 := h0.trans_le hz.1
    have hz1 := hz.2.trans_lt hp
    rw [min_eq_left hz.2, dD_eq hk hkn hz0 hz1]
    have := (h_pos hk hkn hz0 hz1).ne'
    field_simp
  · rw [Hcap_of_ge h1, hi q ⟨h1, hq1.le⟩]; field_simp

/-! ### The middle equation of Theorem 4 -/

/-- `a₀=π₀/g(π₀)`. -/
noncomputable def aZero (n k : ℕ) (lam : ℝ) : ℝ := pZero n k lam / gg n k (pZero n k lam)

/-- The order of the cutoffs, `a̲<a̅<π₀<a₀<1`, with `a₀=π₀/g(π₀)`. -/
theorem aZero_order (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    aLow n k lam < aHigh n k lam ∧ aHigh n k lam < pZero n k lam ∧
      pZero n k lam < aZero n k lam ∧ aZero n k lam < 1 := by
  have h1 := pZero_spec hk hkn hlam
  have hg := gg_pos (n := n) hk hkn h1.1.1 h1.1.2.le
  refine ⟨aLow_lt_aHigh hk hkn hlam, aHigh_lt_pZero hk hkn hlam, ?_, ?_⟩
  · unfold aZero; rw [lt_div_iff₀ hg]
    exact mul_lt_of_lt_one_right h1.1.1 (gg_lt_one hk hkn h1.1.1.le h1.1.2)
  · unfold aZero; rw [div_lt_one hg]; exact lt_gg hk h1.1.1.le h1.1.2

theorem dgg_mem (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 < a) (ha1 : a < 1) (h0 : 0 < p) (h1 : p ≤ 1) :
    a * gg n k p ∈ Set.Ioo (0 : ℝ) 1 := by
  have h2 := gg_pos hk hkn h0 h1
  have h3 := gg_le_one hk hkn h0.le h1
  exact ⟨mul_pos ha0 h2, by nlinarith⟩

/-- The left side of the middle equation decreases strictly in `p`. -/
theorem mid_strictAnti (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 < a) (ha1 : a < 1) {p' : ℝ}
    (h0 : 0 < p) (hpp : p < p') (hp' : p' ≤ 1) :
    Hcap n k (a * gg n k p') p' < Hcap n k (a * gg n k p) p := by
  have h1 := dgg_mem hk hkn ha0 ha1 h0 (hpp.le.trans hp')
  refine (Hcap_antitone_left hk hkn h1.1 (mul_le_mul_of_nonneg_left ?_ ha0.le) hp').trans_lt
    (Hcap_strictAnti_right hk hkn h1.1 h1.2 h0 hpp hp')
  exact (gg_strictMonoOn hk hkn ⟨h0.le, hpp.le.trans hp'⟩ ⟨(h0.trans hpp).le, hp'⟩ hpp).le

theorem mid_continuousOn (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousOn (fun p => Hcap n k (a * gg n k p) p) (Set.Ioo 0 1) := by
  have hg : ContinuousOn (gg n k) (Set.Ioo 0 1) := fun q hq =>
    (hasDerivAt_gg hk hq.1.le hq.2).continuousAt.continuousWithinAt
  have hm : ContinuousOn (fun p => min (a * gg n k p) p) (Set.Ioo 0 1) :=
    (continuousOn_const.mul hg).inf continuousOn_id
  have hm0 : ∀ p ∈ Set.Ioo (0 : ℝ) 1, min (a * gg n k p) p ∈ Set.Ioo (0 : ℝ) 1 := fun p hp =>
    ⟨lt_min (dgg_mem hk hkn ha0 ha1 hp.1 hp.2.le).1 hp.1, (min_le_right _ _).trans_lt hp.2⟩
  refine ContinuousOn.congr (f := fun p => Ncap n k (min (a * gg n k p) p) p / D n k (min (a * gg n k p) p))
    ?_ fun p hp => Hcap_eq_min hk hp.1.le hp.2
  refine ContinuousOn.div ?_ (continuous_D.comp_continuousOn hm) fun p hp =>
    (D_pos hk (hm0 p hp).1.le (hm0 p hp).2).ne'
  unfold Ncap
  refine ((continuousOn_I.comp hm fun p hp => (hm0 p hp).1).sub
    (continuousOn_I.mono fun p hp => hp.1)).add (continuous_D.continuousOn.div
      ((continuousOn_h hk).mono fun p hp => ⟨hp.1.le, hp.2⟩) fun p hp => (h_pos hk hkn hp.1 hp.2).ne')

theorem mid_tendsto (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun p => Hcap n k (a * gg n k p) p) (𝓝[<] 1) (𝓝 (HV n k a)) := by
  have hg : Tendsto (fun p => a * gg n k p) (𝓝[<] 1) (𝓝 a) := by
    simpa using (tendsto_gg_one hk hkn).const_mul a
  have hI1 : Tendsto (I n k) (𝓝[<] 1) (𝓝 0) := by
    have := (hasDerivAt_I (n := n) (k := k) one_pos).continuousAt.tendsto
    rw [I_one] at this; exact this.mono_left nhdsWithin_le_nhds
  have hDh : Tendsto (fun p => D n k p / h n k p) (𝓝[<] 1) (𝓝 0) := by
    have h1 := ((continuous_D (n := n) (k := k)).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    have := h1.mul (tendsto_inv_h hk hkn)
    simpa [div_eq_mul_inv] using this
  have hlim : Tendsto (fun p => Ncap n k (a * gg n k p) p / D n k (a * gg n k p)) (𝓝[<] 1)
      (𝓝 (HV n k a)) := by
    unfold Ncap HV
    refine Tendsto.div ?_ ((continuous_D.tendsto a).comp hg) (D_pos hk ha0.le ha1).ne'
    simpa using (((hasDerivAt_I (n := n) (k := k) ha0).continuousAt.tendsto.comp hg).sub hI1).add hDh
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha1] with p hp
  have h1 := gg_lt_one hk hkn (ha0.trans hp.1).le hp.2
  rw [Hcap_of_lt (by nlinarith [hp.1])]

/-- **Theorem 4, the middle equation.** For `a̲<a<a₀` the equation `λH(ag(p);p)=1` has a unique
solution in `(π₀,1)`, and it satisfies `ag(p)<p`. -/
theorem mid_root (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha : a ∈ Set.Ioo (aLow n k lam) (aZero n k lam)) :
    ∃! p, p ∈ Set.Ioo (pZero n k lam) 1 ∧ lam * Hcap n k (a * gg n k p) p = 1 := by
  have hr := aLow_spec hk hkn hlam
  have hp := pZero_spec hk hkn hlam
  have ha0 : 0 < a := hr.1.1.trans ha.1
  have ha1 : a < 1 := ha.2.trans (aZero_order hk hkn hlam).2.2.2
  have hgp := gg_pos (n := n) hk hkn hp.1.1 hp.1.2.le
  have h1 : a * gg n k (pZero n k lam) < pZero n k lam := by
    have := ha.2; unfold aZero at this; rwa [lt_div_iff₀ hgp] at this
  have h2 : 1 / lam < Hcap n k (a * gg n k (pZero n k lam)) (pZero n k lam) := by
    have := inv_h_lt_Hcap hk hkn (dgg_mem hk hkn ha0 ha1 hp.1.1 hp.1.2.le).1 h1 hp.1.2.le
    rwa [hp.2] at this
  have h3 : HV n k a < 1 / lam := by
    rw [lt_div_iff₀ hlam, mul_comm, ← hr.2]
    exact mul_lt_mul_of_pos_left (HV_strictAntiOn hk hkn hr.1 ⟨ha0, ha1⟩ ha.1) hlam
  obtain ⟨z, hz1, hz2⟩ := (((mid_tendsto hk hkn ha0 ha1).eventually_lt_const h3).and
    (Ioo_mem_nhdsLT hp.1.2)).exists
  obtain ⟨p, hpI, hpe⟩ := intermediate_value_Icc' hz2.1.le
    ((mid_continuousOn hk hkn ha0 ha1).mono fun t ht =>
      ⟨hp.1.1.trans_le ht.1, ht.2.trans_lt hz2.2⟩) ⟨hz1.le, h2.le⟩
  have hp0 : pZero n k lam < p := by
    rcases eq_or_lt_of_le hpI.1 with h | h
    · rw [← h] at hpe; exact absurd hpe h2.ne'
    · exact h
  have hp1 : p < 1 := hpI.2.trans_lt hz2.2
  have e : ∀ x : ℝ, lam * x = 1 ↔ x = 1 / lam := fun x => by
    rw [eq_div_iff hlam.ne', mul_comm]
  refine ⟨p, ⟨⟨hp0, hp1⟩, (e _).2 hpe⟩, ?_⟩
  rintro q ⟨hq, hqe⟩
  have hqe' := (e _).1 hqe
  rcases lt_trichotomy q p with h | h | h
  · exact absurd (hpe.trans hqe'.symm) (mid_strictAnti hk hkn ha0 ha1 (hp.1.1.trans hq.1) h hp1.le).ne
  · exact h
  · exact absurd (hqe'.trans hpe.symm) (mid_strictAnti hk hkn ha0 ha1 (hp.1.1.trans hp0) h hq.2.le).ne

/-- At a root `p>π₀` of the middle equation, `y=ag(p)<p`. -/
theorem mid_root_lt (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (hp : p ∈ Set.Ioo (pZero n k lam) 1)
    (hroot : lam * Hcap n k q p = 1) : q < p := by
  by_contra hcon
  push Not at hcon
  have hp0 := pZero_spec hk hkn hlam
  rw [Hcap_of_ge hcon] at hroot
  have h1 := h_strictMonoOn hk hkn ⟨hp0.1.1.le, hp0.1.2⟩ ⟨(hp0.1.1.trans hp.1).le, hp.2⟩ hp.1
  rw [hp0.2] at h1
  have h2 : 0 < h n k p := hlam.trans h1
  rw [mul_one_div, div_eq_one_iff_eq h2.ne'] at hroot
  linarith

end RMUA
