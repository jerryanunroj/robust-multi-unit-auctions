import RobustMultiUnitAuctions.Lottery

/-!
# The pooling count `A_P`, the weight `γ`, and the slope of the loss at one price level
-/

namespace RMUA
open Finset Set

variable {n k : ℕ}

/-- First identity in (A-4), valid for all `q`. -/
theorem one_sub_mul_AP (hkn : k ≤ n) (q : ℝ) : (1 - q) * AP n k q = A n k q - k * q := by
  set u : ℕ → ℝ := fun j => binP n j q with hu
  have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ range (n + 1), f j =
      ∑ j ∈ range (k + 1), f j + ∑ j ∈ Finset.Ico (k + 1) (n + 1), f j := fun f => by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  set S := ∑ j ∈ range k, u j
  set R := ∑ j ∈ Finset.Ico (k + 1) (n + 1), u j
  have h1 : S + u k + R = 1 := by
    have := sum_binP n q
    rw [hsplit, Finset.sum_range_succ] at this
    exact this
  -- the partial mean
  set M := ∑ j ∈ range (k + 1), (j : ℝ) * u j
  have hM : (1 - q) * M = q * (n * S - (M - k * u k)) := by
    have e1 : M = ∑ j ∈ range k, ((j : ℝ) + 1) * u (j + 1) := by
      simp only [M]; rw [Finset.sum_range_succ']; simp
    have e2 : M - k * u k = ∑ j ∈ range k, (j : ℝ) * u j := by
      simp only [M]; rw [Finset.sum_range_succ]; ring
    rw [e2, e1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := binP_step n j q
    simp only [hu]; linear_combination this
  have hA : A n k q = M + k * R := by
    rw [A_eq_sum, hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [min_eq_left (by omega)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [min_eq_right (by omega)]
  have hP : (1 - q) * AP n k q = (n - k) * q * S + (1 - q) * (k * R) := by
    unfold AP binE
    rw [hsplit, mul_add]
    congr 1
    · rw [Finset.sum_range_succ', mul_add]
      have h0 : bfun n k 0 = 0 := by simp [bfun]
      rw [h0, zero_mul, mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      unfold bfun
      rw [if_pos (by omega)]
      have hd : (n : ℝ) - (j + 1 : ℕ) + 1 ≠ 0 := by
        have : (j : ℝ) < n := by exact_mod_cast hj.trans_le hkn
        push_cast; linarith
      have := binP_step n j q
      simp only [hu]
      push_cast at hd ⊢
      field_simp
      linear_combination ((n : ℝ) - k) * this
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      unfold bfun; rw [if_neg (by omega)]
  rw [hP, hA]
  linear_combination (-(k : ℝ) * q) * h1 - hM

theorem AP_eq (hkn : k ≤ n) {q : ℝ} (hq : q < 1) : AP n k q = (A n k q - k * q) / (1 - q) := by
  rw [← one_sub_mul_AP hkn, mul_div_cancel_left₀ _ (sub_pos.2 hq).ne']

theorem continuous_AP : Continuous (AP n k) := continuous_binE _ _

/-- Second identity in (A-4): `A_P' = n J/(1-q)^2 = A' γ/(1-q)`. -/
theorem hasDerivAt_AP (hkn : k ≤ n) (hn : 1 ≤ n) {q : ℝ} (hq : q < 1) :
    HasDerivAt (AP n k) (n * J n k q / (1 - q) ^ 2) q := by
  have h1 : (1 - q) ≠ 0 := (sub_pos.2 hq).ne'
  have e : AP n k =ᶠ[nhds q] fun q => (A n k q - k * q) / (1 - q) := by
    filter_upwards [Iio_mem_nhds hq] with z hz using AP_eq hkn hz
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  refine (((hasDerivAt_A q).sub ((hasDerivAt_id q).const_mul (k : ℝ))).div
    ((hasDerivAt_id q).const_sub 1) h1).congr_deriv ?_
  have := n_mul_L hkn hn q
  simp only [id, J, Pi.sub_apply]
  congr 1
  linear_combination this

theorem AP_deriv_eq (hk : 1 ≤ k) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    (n : ℝ) * J n k q / (1 - q) ^ 2 = n * D n k q * (gam n k q / (1 - q)) := by
  have h2 : (1 - q) ≠ 0 := (sub_pos.2 h1).ne'
  have h3 := (D_pos (n := n) hk h0 h1).ne'
  unfold gam; field_simp

/-- First identity in (A-2). -/
theorem L_eq_sum (hk : 1 ≤ k) (hkn : k ≤ n) (q : ℝ) :
    L n k q = (1 - q) * ∑ j ∈ range k, binP (n - 1) j q * (((k : ℝ) - j) / ((n : ℝ) - j)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (k : ℝ) - A n k q = ∑ j ∈ range k, ((k : ℝ) - j) * binP n j q := by
    have e : (k : ℝ) - A n k q = ∑ j ∈ range (n + 1), ((k : ℝ) - ((min j k : ℕ) : ℝ)) * binP n j q := by
      rw [A_eq_sum]; simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_binP, mul_one]
    rw [e, ← Finset.sum_subset (Finset.range_mono (by omega : k ≤ n + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj; rw [min_eq_left hj.le]
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj; rw [min_eq_right hj]; ring
  rw [L_eq hkn (by omega), h1, Finset.mul_sum, div_eq_iff hn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hnj : (n : ℝ) - j ≠ 0 := by
    have : (j : ℝ) < n := by exact_mod_cast hj.trans_le hkn
    linarith
  have h2 : ((n : ℝ) - j) * n.choose j = n * (n - 1).choose j := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := Nat.choose_mul_succ_eq m j
    have h3 : (m.choose j : ℝ) * (m + 1) = (m + 1).choose j * ((m + 1 : ℕ) - j : ℝ) := by
      rw [← Nat.cast_sub (by omega)]; exact_mod_cast this
    simp only [Nat.add_sub_cancel]; push_cast at h3 ⊢; linarith
  have e : n - j = (n - 1 - j) + 1 := by omega
  unfold binP
  rw [e, pow_succ]
  field_simp
  linear_combination ((k : ℝ) - j) * q ^ j * (1 - q) ^ (n - 1 - j) * (1 - q) * h2

/-- Second identity in (A-2): `γ(q)=E[(n-k)/(n-Z) | Z<k]`. -/
theorem gam_eq_sum (hk : 1 ≤ k) (hkn : k ≤ n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    gam n k q = (∑ j ∈ range k, ((n : ℝ) - k) / ((n : ℝ) - j) * binP (n - 1) j q) / D n k q := by
  have h2 : (1 - q) ≠ 0 := (sub_pos.2 h1).ne'
  have h3 := (D_pos (n := n) hk h0 h1).ne'
  unfold gam J
  rw [L_eq_sum hk hkn, div_eq_div_iff (mul_ne_zero h2 h3) h3]
  have : D n k q - ∑ j ∈ range k, binP (n - 1) j q * (((k : ℝ) - j) / ((n : ℝ) - j)) =
      ∑ j ∈ range k, ((n : ℝ) - k) / ((n : ℝ) - j) * binP (n - 1) j q := by
    rw [D_eq_sum hkn hk, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hnj : (n : ℝ) - j ≠ 0 := by
      have : (j : ℝ) < n := by exact_mod_cast hj.trans_le hkn
      linarith
    field_simp; ring
  rw [← this]; ring

theorem gam_monotoneOn (hk : 1 ≤ k) (hkn : k ≤ n) : MonotoneOn (gam n k) (Set.Ico 0 1) := by
  intro q hq z hz hqz
  rw [gam_eq_sum hk hkn hq.1 hq.2, gam_eq_sum hk hkn hz.1 hz.2,
    div_le_div_iff₀ (D_pos hk hq.1 hq.2) (D_pos hk hz.1 hz.2), D_eq_sum hkn hk, D_eq_sum hkn hk]
  refine sum_mul_sum_le (fun i hi j hj hij => ?_) (fun i hi j hj hij => ?_)
  · rw [Finset.mem_range] at hi hj
    have h1 : (j : ℝ) < n := by exact_mod_cast hj.trans_le hkn
    have h2 : (i : ℝ) < j := by exact_mod_cast hij
    have h3 : (k : ℝ) ≤ n := by exact_mod_cast hkn
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  · rw [Finset.mem_range] at hj
    exact binP_mlr hq.1 hqz hz.2.le hij (by omega)

theorem gam_lt_one (hk : 1 ≤ k) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : gam n k q < 1 := by
  unfold gam J
  rw [div_lt_one (mul_pos (sub_pos.2 h1) (D_pos hk h0 h1))]
  linarith [L_pos (n := n) hk h0 h1]

theorem gam_zero (hk : 1 ≤ k) (hkn : k ≤ n) : gam n k 0 = ((n : ℝ) - k) / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold gam; rw [J_zero hk hkn, D_zero hk]; field_simp; simp

theorem gam_ge (hk : 1 ≤ k) (hkn : k ≤ n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    ((n : ℝ) - k) / n ≤ gam n k q := by
  rw [← gam_zero hk hkn]
  exact gam_monotoneOn hk hkn ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0

/-- `γ/(1-q)` is strictly increasing. -/
theorem gam_div_strictMonoOn (hk : 1 ≤ k) (hkn : k < n) :
    StrictMonoOn (fun q => gam n k q / (1 - q)) (Set.Ico 0 1) := by
  intro q hq z hz hqz
  have h1 := gam_monotoneOn hk hkn.le hq hz hqz.le
  have h2 := gam_pos hk hkn hq.1 hq.2
  have h3 : 0 < 1 - z := sub_pos.2 hz.2
  exact div_lt_div₀' h1 (by linarith) (h2.trans_le h1) h3

/-! ### Loss at one price level (Lemma 3) -/

/-- `ℓ(q) = (λ-α)A(q) - β A_P(q) - K C(q)`; in the paper `α = t g_V(t)`, `β = (t-a) g_P(t)` and
`K = G(t)`. -/
noncomputable def ell (n k : ℕ) (lam α β K q : ℝ) : ℝ :=
  (lam - α) * A n k q - β * AP n k q - K * C n k q

/-- The normalized slope (A-8). -/
noncomputable def slope (n k : ℕ) (lam α β K q : ℝ) : ℝ :=
  lam - α - β * (gam n k q / (1 - q)) - K * h n k q

variable {lam α β K : ℝ}

theorem continuous_ell : Continuous (ell n k lam α β K) :=
  ((continuous_A.const_mul _).sub (continuous_AP.const_mul _)).sub (continuous_C.const_mul _)

theorem hasDerivAt_ell (hk : 1 ≤ k) (hkn : k ≤ n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasDerivAt (ell n k lam α β K) (n * D n k q * slope n k lam α β K q) q := by
  refine ((((hasDerivAt_A q).const_mul _).sub
    ((hasDerivAt_AP hkn (by omega) h1).const_mul _)).sub ((hasDerivAt_C q).const_mul _)).congr_deriv ?_
  rw [AP_deriv_eq hk h0 h1, ← h_mul_D hk h0 h1, slope]; ring

/-- The slope is strictly decreasing when `K>0`. -/
theorem slope_strictAntiOn (hk : 1 ≤ k) (hkn : k < n) (hβ : 0 ≤ β) (hK : 0 < K) :
    StrictAntiOn (slope n k lam α β K) (Set.Ico 0 1) := by
  intro q hq z hz hqz
  have h1 := (gam_div_strictMonoOn hk hkn).monotoneOn hq hz hqz.le
  have h2 := h_strictMonoOn hk hkn hq hz hqz
  simp only at h1
  unfold slope
  nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_lt_mul_of_pos_left h2 hK]

theorem slope_antitoneOn (hk : 1 ≤ k) (hkn : k < n) (hβ : 0 ≤ β) (hK : 0 ≤ K) :
    AntitoneOn (slope n k lam α β K) (Set.Ico 0 1) := by
  intro q hq z hz hqz
  have h1 := (gam_div_strictMonoOn hk hkn).monotoneOn hq hz hqz
  have h2 := (h_strictMonoOn hk hkn).monotoneOn hq hz hqz
  simp only at h1
  unfold slope
  nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_le_mul_of_nonneg_left h2 hK]

/-- If the slope vanishes at `q₀∈(0,1)`, then `q₀` is the unique global maximizer on `[0,1]`. -/
theorem ell_lt_of_slope_zero (hk : 1 ≤ k) (hkn : k < n) (hβ : 0 ≤ β) (hK : 0 < K) {q₀ : ℝ}
    (h0 : 0 < q₀) (h1 : q₀ < 1) (hs : slope n k lam α β K q₀ = 0) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (hne : q ≠ q₀) : ell n k lam α β K q < ell n k lam α β K q₀ := by
  have hanti := slope_strictAntiOn (lam := lam) (α := α) hk hkn hβ hK
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : StrictMonoOn (ell n k lam α β K) (Set.Icc 0 q₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_ell.continuousOn fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(hasDerivAt_ell hk hkn.le hz.1.le (hz.2.trans h1)).deriv]
      have := hanti ⟨hz.1.le, hz.2.trans h1⟩ ⟨h0.le, h1⟩ hz.2
      rw [hs] at this
      exact mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < n))
        (D_pos hk hz.1.le (hz.2.trans h1))) this
    exact hm ⟨hq.1, h.le⟩ ⟨h0.le, le_rfl⟩ h
  · have hm : StrictAntiOn (ell n k lam α β K) (Set.Icc q₀ 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_ell.continuousOn fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(hasDerivAt_ell hk hkn.le (h0.trans hz.1).le hz.2).deriv]
      have := hanti ⟨h0.le, h1⟩ ⟨(h0.trans hz.1).le, hz.2⟩ hz.1
      rw [hs] at this
      exact mul_neg_of_pos_of_neg (mul_pos (by exact_mod_cast (by omega : 0 < n))
        (D_pos hk (h0.trans hz.1).le hz.2)) this
    exact hm ⟨le_rfl, h1.le⟩ ⟨h.le, hq.2⟩ h

end RMUA
