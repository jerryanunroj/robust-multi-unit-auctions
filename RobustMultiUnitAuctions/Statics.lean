import RobustMultiUnitAuctions.Theorem2

/-!
# Proposition 3, the value of support information, and mandatory sale (Corollary 1)
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b x c lam : ℝ}

/-! ### Proposition 3 -/

/-- If `D'(z)/D'(q) > D(z)/D(q)` for `q<z<1`, both averages are larger for the primed parameters. -/
theorem averages_lt {n' k' : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hk' : 1 ≤ k') (hkn' : k' < n')
    (h : ∀ q z : ℝ, 0 < q → q < z → z < 1 → D n k z * D n' k' q < D n' k' z * D n k q) {q : ℝ}
    (h0 : 0 < q) (h1 : q < 1) : HV n k q < HV n' k' q ∧ HP n k q < HP n' k' q := by
  have hD := D_pos (n := n) hk h0.le h1
  have hD' := D_pos (n := n') hk' h0.le h1
  have hratio : ∀ z ∈ Set.Ioo q 1, D n k z / D n k q < D n' k' z / D n' k' q := fun z hz => by
    rw [div_lt_div_iff₀ hD hD']; exact h q z h0 hz.1 hz.2
  have hq1 : ∀ z ∈ Set.Icc q 1, z ≠ 0 := fun z hz => (h0.trans_le hz.1).ne'
  have cont1 : ∀ m l, ContinuousOn (fun z => D m l z / D m l q * (1 / z)) (Set.Icc q 1) := fun m l =>
    ((continuous_D.div_const _).continuousOn).mul (continuousOn_const.div continuousOn_id hq1)
  have cont2 : ∀ m l, ContinuousOn (fun z => D m l z / D m l q * ((1 - z) / z)) (Set.Icc q 1) :=
    fun m l => ((continuous_D.div_const _).continuousOn).mul
      ((continuousOn_const.sub continuousOn_id).div continuousOn_id hq1)
  have cont3 : ∀ m l, ContinuousOn (fun z => D m l z / D m l q) (Set.Icc q 1) := fun m l =>
    (continuous_D.div_const _).continuousOn
  have mid : (q + 1) / 2 ∈ Set.Ioo q 1 := ⟨by linarith, by linarith⟩
  have key : ∀ (w : ℝ → ℝ), (∀ z ∈ Set.Icc q 1, 0 ≤ w z) → (∀ z ∈ Set.Ioo q 1, 0 < w z) →
      ContinuousOn (fun z => D n k z / D n k q * w z) (Set.Icc q 1) →
      ContinuousOn (fun z => D n' k' z / D n' k' q * w z) (Set.Icc q 1) →
      ∫ z in q..1, D n k z / D n k q * w z < ∫ z in q..1, D n' k' z / D n' k' q * w z := by
    intro w w0 w1 c1 c2
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h1 c1 c2
      (fun z hz => ?_) ⟨_, ⟨mid.1.le, mid.2.le⟩, mul_lt_mul_of_pos_right (hratio _ mid) (w1 _ mid)⟩
    refine mul_le_mul_of_nonneg_right ?_ (w0 z ⟨hz.1.le, hz.2⟩)
    rcases eq_or_lt_of_le hz.2 with h2 | h2
    · rw [h2, D_one hkn, D_one hkn']; simp
    · exact (hratio z ⟨hz.1, h2⟩).le
  have k1 := key (fun z => 1 / z) (fun z hz => by have := h0.trans_le hz.1; positivity)
    (fun z hz => by have := h0.trans hz.1; positivity) (cont1 _ _) (cont1 _ _)
  have k2 := key (fun z => (1 - z) / z)
    (fun z hz => div_nonneg (sub_nonneg.2 hz.2) (h0.trans_le hz.1).le)
    (fun z hz => div_pos (sub_pos.2 hz.2) (h0.trans hz.1)) (cont2 _ _) (cont2 _ _)
  have k3 := key (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => one_pos)
    (by simpa using cont3 n k) (by simpa using cont3 n' k')
  have eV : ∀ m l, HV m l q = ∫ z in q..1, D m l z / D m l q * (1 / z) := by
    intro m l
    rw [HV, I, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun z _ => by ring
  have eN : ∀ m l, (I m l q - L m l q) / D m l q = ∫ z in q..1, D m l z / D m l q * ((1 - z) / z) := by
    intro m l
    rw [I_sub_L h0, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun z _ => by ring
  have eL : ∀ m l, L m l q / D m l q = ∫ z in q..1, D m l z / D m l q * 1 := by
    intro m l
    rw [L, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun z _ => by ring
  refine ⟨by rw [eV, eV]; exact k1, ?_⟩
  have hJ := J_pos hk hkn h0.le h1
  have hJ' := J_pos hk' hkn' h0.le h1
  rw [← eN, ← eN] at k2
  rw [← eL, ← eL] at k3
  have e1 : ∀ m l, 0 < D m l q → J m l q / D m l q = 1 - q - L m l q / D m l q := by
    intro m l hm; unfold J; field_simp
  have e2 : ∀ m l, 0 < D m l q → HP m l q = ((I m l q - L m l q) / D m l q) / (J m l q / D m l q) := by
    intro m l hm; unfold HP; rw [div_div_div_cancel_right₀ hm.ne']
  have p1 : 0 < J n k q / D n k q := div_pos hJ hD
  have p2 : 0 < J n' k' q / D n' k' q := div_pos hJ' hD'
  rw [e2 _ _ hD, e2 _ _ hD', div_lt_div_iff₀ p1 p2]
  have p3 : J n' k' q / D n' k' q < J n k q / D n k q := by rw [e1 _ _ hD, e1 _ _ hD']; linarith
  have p4 : 0 ≤ (I n k q - L n k q) / D n k q := by
    rw [eN]
    exact intervalIntegral.integral_nonneg h1.le fun z hz =>
      mul_nonneg (div_nonneg (D_nonneg (h0.trans_le hz.1).le hz.2) hD.le)
        (div_nonneg (sub_nonneg.2 hz.2) (h0.trans_le hz.1).le)
  calc _ ≤ (I n k q - L n k q) / D n k q * (J n k q / D n k q) := mul_le_mul_of_nonneg_left p3.le p4
    _ < _ := mul_lt_mul_of_pos_right k2 p1

/-- Adding a unit: `D_{k+1}=D_k+P_k`. -/
theorem D_succ_k (hkn : k < n) (q : ℝ) : D n (k + 1) q = D n k q + binP (n - 1) k q := by
  have : binP (n - 1) k q = binE (n - 1) (fun j => if j = k then 1 else 0) q := by
    unfold binE
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [this]; unfold D
  rw [← binE_add]
  refine binE_congr (fun j _ => ?_) q
  rcases lt_trichotomy j k with h | h | h
  · rw [if_pos (by omega), if_pos h, if_neg (by omega)]; norm_num
  · rw [if_pos (by omega), if_neg (by omega), if_pos h]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num

/-- Adding a rival: `D_{n+1}=D_n-qP_{k-1}`. -/
theorem D_succ_n (hk : 1 ≤ k) (hkn : k ≤ n) (q : ℝ) :
    D (n + 1) k q = D n k q - q * binP (n - 1) (k - 1) q := by
  have h1 : binP (n - 1) (k - 1) q = binE (n - 1) (fun j => if j = k - 1 then 1 else 0) q := by
    unfold binE
    rw [Finset.sum_eq_single (k - 1)]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have h2 : binE (n - 1) (fun j => if j + 1 < k then (1 : ℝ) else 0) q = D n k q
      - binE (n - 1) (fun j => if j = k - 1 then 1 else 0) q := by
    unfold D
    rw [← binE_sub]
    refine binE_congr (fun j _ => ?_) q
    rcases lt_trichotomy j (k - 1) with h | h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; norm_num
    · rw [if_neg (by omega), if_pos (by omega), if_pos h]; norm_num
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
  have h3 : D (n + 1) k q = binE (n - 1 + 1) (fun j => if j < k then 1 else 0) q := by
    unfold D; congr 1; omega
  rw [h3, binE_succ, h2, ← h1]; change _ + (1 - q) * D n k q = _; ring

theorem ratio_k (hk : 1 ≤ k) (hkn : k < n) {q z : ℝ} (h0 : 0 < q) (hqz : q < z) (hz : z < 1) :
    D n k z * D n (k + 1) q < D n (k + 1) z * D n k q := by
  rw [D_succ_k hkn, D_succ_k hkn]
  have h1 := h_strictMonoOn hk hkn ⟨h0.le, hqz.trans hz⟩ ⟨(h0.trans hqz).le, hz⟩ hqz
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold h at h1
  rw [div_lt_div_iff₀ (D_pos hk h0.le (hqz.trans hz)) (D_pos hk (h0.trans hqz).le hz), mul_assoc,
    mul_assoc, mul_lt_mul_iff_right₀ hk0] at h1
  linarith

theorem ratio_n (hk : 1 ≤ k) (hkn : k < n) {q z : ℝ} (h0 : 0 < q) (hqz : q < z) (hz : z < 1) :
    D (n + 1) k z * D n k q < D n k z * D (n + 1) k q := by
  rw [D_succ_n hk hkn.le, D_succ_n hk hkn.le]
  have h1 : binP (n - 1) (k - 1) q * D n k z ≤ binP (n - 1) (k - 1) z * D n k q := by
    rw [D_eq_sum hkn.le hk, D_eq_sum hkn.le hk, mul_sum, mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    rcases Nat.lt_or_ge j (k - 1) with h | h
    · have := binP_mlr h0.le hqz.le hz.le h (by omega : k - 1 ≤ n - 1)
      linarith
    · have : j = k - 1 := by omega
      rw [this]; linarith
  have h2 : 0 < binP (n - 1) (k - 1) z * D n k q :=
    mul_pos (binP_pos (by omega) (h0.trans hqz) hz) (D_pos hk h0.le (hqz.trans hz))
  nlinarith [mul_le_mul_of_nonneg_left h1 h0.le, mul_lt_mul_of_pos_right hqz h2]

/-- **Proposition 3 (comparative statics).** Both cutoffs increase strictly in the number of units,
decrease strictly in the number of buyers, and increase strictly in the weight `λ`. -/
theorem prop3_k (hk : 1 ≤ k) (hkn : k + 1 < n) (hlam : 0 < lam) :
    aLow n k lam < aLow n (k + 1) lam ∧ aHigh n k lam < aHigh n (k + 1) lam := by
  have hkn' : k < n := by omega
  have hk1 : 1 ≤ k + 1 := by omega
  have hav := fun {q : ℝ} (h0 : 0 < q) (h1 : q < 1) => averages_lt hk hkn' hk1 hkn
    (fun q z h0 hz h1 => ratio_k hk hkn' h0 hz h1) h0 h1
  have r1 := aLow_spec hk hkn' hlam
  have r2 := aLow_spec hk1 hkn hlam
  have p1 := aHigh_spec hk hkn' hlam
  have p2 := aHigh_spec hk1 hkn hlam
  constructor
  · have := (HV_strictAntiOn hk1 hkn).lt_iff_gt r2.1 r1.1
    rw [← this, ← mul_lt_mul_iff_right₀ hlam, r2.2, ← r1.2]
    exact mul_lt_mul_of_pos_left (hav r1.1.1 r1.1.2).1 hlam
  · have := (HP_strictAntiOn hk1 hkn).lt_iff_gt p2.1 p1.1
    rw [← this, ← mul_lt_mul_iff_right₀ hlam, p2.2, ← p1.2]
    exact mul_lt_mul_of_pos_left (hav p1.1.1 p1.1.2).2 hlam

theorem prop3_n (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    aLow (n + 1) k lam < aLow n k lam ∧ aHigh (n + 1) k lam < aHigh n k lam := by
  have hkn' : k < n + 1 := by omega
  have hav := fun {q : ℝ} (h0 : 0 < q) (h1 : q < 1) => averages_lt hk hkn' hk hkn
    (fun q z h0 hz h1 => ratio_n hk hkn h0 hz h1) h0 h1
  have r1 := aLow_spec hk hkn hlam
  have r2 := aLow_spec hk hkn' hlam
  have p1 := aHigh_spec hk hkn hlam
  have p2 := aHigh_spec hk hkn' hlam
  constructor
  · have := (HV_strictAntiOn hk hkn).lt_iff_gt r1.1 r2.1
    rw [← this, ← mul_lt_mul_iff_right₀ hlam, r1.2, ← r2.2]
    exact mul_lt_mul_of_pos_left (hav r2.1.1 r2.1.2).1 hlam
  · have := (HP_strictAntiOn hk hkn).lt_iff_gt p1.1 p2.1
    rw [← this, ← mul_lt_mul_iff_right₀ hlam, p1.2, ← p2.2]
    exact mul_lt_mul_of_pos_left (hav p2.1.1 p2.1.2).2 hlam

theorem prop3_lam (hk : 1 ≤ k) (hkn : k < n) {lam' : ℝ} (hlam : 0 < lam) (h : lam < lam') :
    aLow n k lam < aLow n k lam' ∧ aHigh n k lam < aHigh n k lam' := by
  have hlam' := hlam.trans h
  have r1 := aLow_spec hk hkn hlam
  have p1 := aHigh_spec hk hkn hlam
  constructor
  · have := aLow_spec hk hkn hlam'
    rw [← (HV_strictAntiOn hk hkn).lt_iff_gt this.1 r1.1, ← mul_lt_mul_iff_right₀ hlam', this.2,
      ← r1.2]
    exact mul_lt_mul_of_pos_right h (HV_pos hk r1.1.1 r1.1.2)
  · have := aHigh_spec hk hkn hlam'
    rw [← (HP_strictAntiOn hk hkn).lt_iff_gt this.1 p1.1, ← mul_lt_mul_iff_right₀ hlam', this.2,
      ← p1.2]
    exact mul_lt_mul_of_pos_right h ((HV_pos hk p1.1.1 p1.1.2).trans (HV_lt_HP hk hkn p1.1.1 p1.1.2))

/-! ### The value of support information -/

theorem Vopt_eq_mid (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam)
    (h : a ∈ Set.Icc (aLow n k lam) (aHigh n k lam)) :
    Vopt n k lam a = lam * W n k a - A n k a := by
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · obtain ⟨e1, -, e3⟩ := table_low hk hkn hlam h1.ge
    rw [Vopt, e1, e3, ← h1]; ring
  rcases eq_or_lt_of_le h.2 with h2 | h2
  · obtain ⟨e1, -, e3⟩ := table_high hk hkn hlam h2.ge
    rw [Vopt, e1, e3, h2, sub_self, zero_div]; ring
  · obtain ⟨e1, -, e3⟩ := table_mid h1 h2
    rw [Vopt, e1, e3]; ring

/-- `∂V/∂a=-nΘ(x)` for every `0<a<1`, including the two cutoffs. By Theorem 2 this is `-nX(a)`. -/
theorem hasDerivAt_Vopt (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 < a) :
    HasDerivAt (Vopt n k lam) (-(n * Theta n k lam (xOpt n k lam a))) a := by
  set r := aLow n k lam with hr
  set ρ := aHigh n k lam with hρ
  have hlt : r < ρ := aLow_lt_aHigh hk hkn hlam
  have rs := aLow_spec hk hkn hlam
  have ps := aHigh_spec hk hkn hlam
  have hρ1 : 1 - ρ ≠ 0 := (sub_pos.2 ps.1.2).ne'
  -- the three smooth pieces
  have pl : ∀ y ≤ r, Vopt n k lam y = lam * W n k r - A n k r := fun y hy => by
    obtain ⟨e1, -, e3⟩ := table_low hk hkn hlam hy; rw [Vopt, e1, e3]; ring
  have ph : ∀ y, ρ ≤ y → Vopt n k lam y = (lam - 1) * ((y - ρ) / (1 - ρ)) * k +
      (1 - (y - ρ) / (1 - ρ)) * (lam * W n k ρ - A n k ρ) := fun y hy => by
    obtain ⟨e1, -, e3⟩ := table_high hk hkn hlam hy; rw [Vopt, e1, e3]
  have dl : HasDerivAt (fun _ : ℝ => lam * W n k r - A n k r) (-(n * Theta n k lam r)) a := by
    rw [hr, Theta_aLow hk hkn hlam]; simpa using hasDerivAt_const a _
  have dm : HasDerivAt (fun y => lam * W n k y - A n k y) (-(n * Theta n k lam a)) a := by
    refine (((hasDerivAt_W ha0).const_mul lam).sub (hasDerivAt_A a)).congr_deriv ?_
    unfold Theta; ring
  have dh : HasDerivAt (fun y => (lam - 1) * ((y - ρ) / (1 - ρ)) * k +
      (1 - (y - ρ) / (1 - ρ)) * (lam * W n k ρ - A n k ρ)) (-(n * Theta n k lam ρ)) a := by
    have h1 : HasDerivAt (fun y => (y - ρ) / (1 - ρ)) (1 / (1 - ρ)) a :=
      ((hasDerivAt_id a).sub_const ρ).div_const _
    refine (((h1.const_mul (lam - 1)).mul_const (k : ℝ)).add
      ((h1.const_sub 1).mul_const _)).congr_deriv ?_
    have h2 := Delta_aHigh hk hkn hlam
    have h3 := n_mul_L (k := k) hkn.le (by omega) ρ
    rw [← hρ] at h2
    unfold Theta W
    unfold Delta J at h2
    field_simp
    linear_combination -(n : ℝ) * h2 + (1 - lam) * h3
  -- left derivative
  have hL : HasDerivWithinAt (Vopt n k lam) (-(n * Theta n k lam (xOpt n k lam a))) (Iic a) a := by
    rcases le_or_gt a r with h | h
    · rw [(table_low hk hkn hlam h).1]
      exact dl.hasDerivWithinAt.congr (fun y hy => pl y (le_trans hy h)) (pl a h)
    rcases le_or_gt a ρ with h' | h'
    · have ex : xOpt n k lam a = a := by
        rcases eq_or_lt_of_le h' with h2 | h2
        · rw [(table_high hk hkn hlam h2.ge).1]; exact h2.symm
        · exact (table_mid h h2).1
      rw [ex]
      refine dm.hasDerivWithinAt.congr_of_eventuallyEq ?_ (Vopt_eq_mid hk hkn hlam ⟨h.le, h'⟩)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y h1 h2
      exact Vopt_eq_mid hk hkn hlam ⟨le_of_lt h2, le_trans h1 h'⟩
    · rw [(table_high hk hkn hlam h'.le).1]
      refine dh.hasDerivWithinAt.congr_of_eventuallyEq ?_ (ph a h'.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h')] with y h2
      exact ph y (le_of_lt h2)
  -- right derivative
  have hR : HasDerivWithinAt (Vopt n k lam) (-(n * Theta n k lam (xOpt n k lam a))) (Ici a) a := by
    rcases lt_or_ge a r with h | h
    · rw [(table_low hk hkn hlam h.le).1]
      refine dl.hasDerivWithinAt.congr_of_eventuallyEq ?_ (pl a h.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y h2 using pl y (le_of_lt h2)
    rcases lt_or_ge a ρ with h' | h'
    · have ex : xOpt n k lam a = a := by
        rcases eq_or_lt_of_le h with h2 | h2
        · rw [(table_low hk hkn hlam h2.ge).1]; exact h2
        · exact (table_mid h2 h').1
      rw [ex]
      refine dm.hasDerivWithinAt.congr_of_eventuallyEq ?_ (Vopt_eq_mid hk hkn hlam ⟨h, h'.le⟩)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h')] with y h1 h2
      exact Vopt_eq_mid hk hkn hlam ⟨le_trans h h1, le_of_lt h2⟩
    · rw [(table_high hk hkn hlam h').1]
      exact dh.hasDerivWithinAt.congr (fun y hy => ph y (le_trans h' hy)) (ph a h')
  have := hL.union hR
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- The marginal value of a higher floor is minus `n` times the service probability of a floor bid,
in every optimal mechanism. -/
theorem value_of_support (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 < a) (ha1 : a < 1)
    {M : Mechanism n k a 1} (hM : IsOptimal lam univ M) :
    HasDerivAt (Vopt n k lam) (-(n * M.service (Fstar n k lam a) a)) a := by
  rw [(theorem2 hk hkn hlam ha0.le ha1 hM).2.2.2.1]
  exact hasDerivAt_Vopt hk hkn hlam ha0

/-! ### Corollary 1: mandatory sale -/

/-- Mechanisms that allocate all `k` units at every profile. -/
def mandatory (n k : ℕ) (a b : ℝ) : Set (Mechanism n k a b) :=
  {M | ∀ v ∈ box n a b, ∑ i, M.x v i = k}

/-- If a coin mechanism serves exactly `k` buyers almost surely, its expected allocation sums to `k`. -/
theorem CoinMechanism.sum_x_eq (M : CoinMechanism n k a b) (v : Fin n → ℝ)
    (h : ∀ᵐ ω ∂M.μ, (M.win ω v).ncard = k) : ∑ i, M.toMechanism.x v i = k := by
  classical
  have h1 : ∀ i, M.toMechanism.x v i =
      ∫ ω, ({ω | i ∈ M.win ω v} : Set M.Ω).indicator (fun _ => (1 : ℝ)) ω ∂M.μ := fun i => by
    rw [integral_indicator_const _ (M.measurableSet_section v i), smul_eq_mul, mul_one]; rfl
  simp_rw [h1]
  rw [← integral_finset_sum _ fun i _ =>
    (integrable_const _).indicator (M.measurableSet_section v i)]
  have h2 : ∀ᵐ ω ∂M.μ, ∑ i, ({ω | i ∈ M.win ω v} : Set M.Ω).indicator (fun _ => (1 : ℝ)) ω = k := by
    filter_upwards [h] with ω hω
    rw [Set.ncard_eq_toFinset_card'] at hω
    simp only [Set.indicator, Set.mem_setOf_eq]
    rw [← sum_filter]
    simpa using hω
  rw [integral_congr_ae h2]; simp

/-- A lottery that never uses the Vickrey format sells all units at every profile. -/
theorem lottery_pool_mandatory (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b)
    (hV : ℓ.KV = 0) : (lotteryAuction ha hab hkn ℓ).toMechanism ∈ mandatory n k a b := by
  intro v _
  refine CoinMechanism.sum_x_eq _ v ?_
  change ∀ᵐ ω ∂(ℓ.coinLaw.prod (permLaw n)), {i | lotteryWins k ω v i}.ncard = k
  have h1 : ∀ᵐ z ∂ℓ.coinLaw, z.1 = true := by
    unfold Lottery.coinLaw
    rw [hV, Measure.map_zero, zero_add]
    have hm : Measurable fun s : ℝ => (true, s) := measurable_const.prodMk measurable_id
    exact (ae_map_iff (f := fun s : ℝ => (true, s)) (p := fun z : Bool × ℝ => z.1 = true)
      hm.aemeasurable (measurable_fst (measurableSet_singleton true))).2
      (Eventually.of_forall fun _ => rfl)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with ω hω
  have e : {i | lotteryWins k ω v i} = {i | poolWins k ω.1.2 ω.2 v i} := by
    ext i; simp [lotteryWins, hω]
  rw [e, ncard_poolWins, min_eq_left hkn]

theorem sales_mandatory {M : Mechanism n k a b} (hM : M ∈ mandatory n k a b) {F : Measure ℝ}
    (hF : IsLaw a b F) : M.sales F = k := by
  haveI := hF.prob
  unfold Mechanism.sales
  rw [integral_congr_ae (hF.ae_box.mono fun v hv => hM v hv)]; simp

/-- The parameters of the pure pooling solution at an arbitrary floor; `c` may be negative. -/
theorem thrHyp_mandatory (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1) :
    ThrHyp n k lam a (aHigh n k lam) ((a - aHigh n k lam) / (1 - aHigh n k lam)) ∧
    erU (aHigh n k lam) ((a - aHigh n k lam) / (1 - aHigh n k lam)) = a := by
  have hρ := aHigh_spec hk hkn hlam
  have h1 : 0 < 1 - aHigh n k lam := sub_pos.2 hρ.1.2
  have hu : erU (aHigh n k lam) ((a - aHigh n k lam) / (1 - aHigh n k lam)) = a := by
    unfold erU; field_simp; ring
  refine ⟨⟨hk, hkn, hlam, hρ.1.1, hρ.1.2, ?_, hu.ge, ?_, (Delta_aHigh hk hkn hlam).ge,
    fun _ => Delta_aHigh hk hkn hlam, fun h => absurd hu.symm h⟩, hu⟩
  · rw [div_lt_one h1]; linarith
  · exact ((Theta_pos_iff hk hkn hlam hρ.1).2 (aLow_lt_aHigh hk hkn hlam)).le

theorem formatRule_pool (H : ThrHyp n k lam a x c) (hD : Delta n k lam x = 0) :
    FormatRule n k lam x c ∅ := by
  refine ⟨MeasurableSet.empty, fun t ht h => ?_, fun t _ _ h => h⟩
  have := (H.GP_lt_GV_iff ht).1 h
  rw [hD] at this
  exact absurd this (not_lt.2 (mul_pos H.hlam (Gam_pos H.hk H.hkn (H.qmem ht).1 (H.qmem ht).2)).le)

/-- **Corollary 1 (mandatory sale).** When all units must be allocated, the pure pooling solution of
the last row of Theorem 1 is a saddle point for every `a`, with the value (A-6) at `x=a̅`, `u=a`,
`c=(a-a̅)/(1-a̅)`; mandatory sale is strictly costly exactly when `a<a̅`. -/
theorem corollary1 (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let ρ := aHigh n k lam
    let c := (a - ρ) / (1 - ρ)
    let V := (lam - 1) * c * k + (1 - c) * (lam * W n k ρ - A n k ρ)
    (∃ (H : ThrHyp n k lam a ρ c) (hS : FormatRule n k lam ρ c ∅),
      (thrLottery H hS).KV = 0 ∧
      let M := (thrAuction ha0 H hS).toMechanism
      M ∈ mandatory n k a 1 ∧ IsOptimal lam (mandatory n k a 1) M ∧
      IsLaw a 1 (erLaw ρ c) ∧
      (∀ F ∈ Laws a 1, loss lam M F ≤ loss lam M (erLaw ρ c)) ∧
      loss lam M (erLaw ρ c) = ((V : ℝ) : EReal) ∧
      ∀ M' ∈ mandatory n k a 1, loss lam M (erLaw ρ c) ≤ loss lam M' (erLaw ρ c)) ∧
    value lam (mandatory n k a 1) = ((V : ℝ) : EReal) ∧
    (value lam (univ : Set (Mechanism n k a 1)) < value lam (mandatory n k a 1) ↔ a < ρ) := by
  intro ρ c V
  obtain ⟨H, hu⟩ := thrHyp_mandatory (a := a) hk hkn hlam ha1
  have hS := formatRule_pool H (Delta_aHigh hk hkn hlam)
  have hKV : (thrLottery H hS).KV = 0 := by
    rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [H.ae_KV hS] with t ht using ht.2
  have hM : (thrAuction ha0 H hS).toMechanism ∈ mandatory n k a 1 :=
    lottery_pool_mandatory ha0 _ hkn.le _ hKV
  have hlow : ∀ M' ∈ mandatory n k a 1, ((V : ℝ) : EReal) ≤ loss lam M' (erLaw ρ c) := by
    intro M' hM'
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (M'.le_loss ha1.le ha0 lam H.isLaw)
    have h1 := M'.revR_erLaw_le ha0 H.hx H.hx1.le H.hc H.ha ha1.le
    rw [sales_mandatory hM' H.isLaw] at h1
    rw [Bench_erLaw H.hx H.hx1.le H.hc hkn.le H.ha]
    simp only [V]; nlinarith
  have hup : ∀ F ∈ Laws a 1, loss lam (thrAuction ha0 H hS).toMechanism F ≤ ((V : ℝ) : EReal) :=
    fun F hF => (H.nature hS ha0 hF).1
  have hstar : loss lam (thrAuction ha0 H hS).toMechanism (erLaw ρ c) = ((V : ℝ) : EReal) :=
    H.loss_star hS ha0
  have hsv := saddle_value hM H.isLaw hup hlow
  refine ⟨⟨H, hS, hKV, hM, hsv.2.2.1, H.isLaw, fun F hF => (hup F hF).trans hstar.ge, hstar,
    fun M' hM' => hstar.le.trans (hlow M' hM')⟩, hsv.1, ?_⟩
  obtain ⟨S, hS'⟩ := exists_formatRule (a := a) hk hkn hlam ha1
  have hT1 := theorem1 hk hkn hlam ha0 ha1 hS'
  have hle : value lam (univ : Set (Mechanism n k a 1)) ≤ value lam (mandatory n k a 1) :=
    le_iInf₂ fun M' _ => iInf₂_le (f := fun M' _ => worstLoss lam M') M' (mem_univ M')
  constructor
  · intro h
    by_contra h1
    push Not at h1
    refine h.ne ?_
    rw [hT1.2.2.2.2.2.1, hsv.1]
    obtain ⟨e1, -, e3⟩ := table_high hk hkn hlam h1
    rw [Vopt, e1, e3]
  · intro h
    refine lt_of_le_of_ne hle fun heq => ?_
    have hopt : IsOptimal lam univ (thrAuction ha0 H hS).toMechanism :=
      ⟨mem_univ _, hsv.2.1.trans (hsv.1.symm.trans heq.symm)⟩
    have h2 := (theorem2 hk hkn hlam ha0 ha1 hopt).2.2.2.2
    rw [sales_mandatory hM (theorem1_law hk hkn hlam ha1).1, sub_self] at h2
    obtain ⟨-, s2, -, s4⟩ := slacks (a := a) hk hkn hlam ha1
    have h3 : Delta n k lam (xOpt n k lam a) = 0 := by
      have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact (mul_eq_zero.1 h2.symm).resolve_left hn
    exact absurd (s4.1 h3) (not_le.2 h)

end RMUA
