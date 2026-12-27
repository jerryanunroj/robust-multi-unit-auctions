import RobustMultiUnitAuctions.Remarks

/-!
# Three buyers and two units: closed forms, and rational bounds for logarithms

Closed forms for `n=3`, `k=2`, and the two-sided series bounds that turn each numerical statement of the
paper into a comparison of rational numbers.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

theorem nlog_lo {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) (N : ℕ) :
    2 * ∑ i ∈ Finset.range N, ((1 - q) / (1 + q)) ^ (2 * i + 1) / (2 * i + 1) ≤ -Real.log q := by
  have hy0 : 0 ≤ (1 - q) / (1 + q) := div_nonneg (by linarith) (by linarith)
  have hy1 : (1 - q) / (1 + q) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h := Real.sum_range_le_log_div hy0 hy1 N
  have e : (1 + (1 - q) / (1 + q)) / (1 - (1 - q) / (1 + q)) = q⁻¹ := by
    have : (1 + q) ≠ 0 := by linarith
    have h2 : 1 - (1 - q) / (1 + q) = 2 * q / (1 + q) := by field_simp; ring
    have h3 : 1 + (1 - q) / (1 + q) = 2 / (1 + q) := by field_simp; ring
    rw [h2, h3]; field_simp
  rw [e, Real.log_inv] at h; linarith

theorem nlog_hi {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) (N : ℕ) :
    -Real.log q ≤ 2 * (∑ i ∈ Finset.range N, ((1 - q) / (1 + q)) ^ (2 * i + 1) / (2 * i + 1) +
      ((1 - q) / (1 + q)) ^ (2 * N + 1) / (1 - ((1 - q) / (1 + q)) ^ 2)) := by
  have hy0 : 0 ≤ (1 - q) / (1 + q) := div_nonneg (by linarith) (by linarith)
  have hy1 : (1 - q) / (1 + q) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h := Real.log_div_le_sum_range_add hy0 hy1 N
  have e : (1 + (1 - q) / (1 + q)) / (1 - (1 - q) / (1 + q)) = q⁻¹ := by
    have : (1 + q) ≠ 0 := by linarith
    have h2 : 1 - (1 - q) / (1 + q) = 2 * q / (1 + q) := by field_simp; ring
    have h3 : 1 + (1 - q) / (1 + q) = 2 / (1 + q) := by field_simp; ring
    rw [h2, h3]; field_simp
  rw [e, Real.log_inv] at h; linarith

theorem A32 (q : ℝ) : A 3 2 q = 3 * q - q ^ 3 := by
  unfold A binE binP; norm_num [Finset.sum_range_succ, Nat.choose]; ring
theorem D32 (q : ℝ) : D 3 2 q = 1 - q ^ 2 := by
  unfold D binE binP; norm_num [Finset.sum_range_succ, Nat.choose]; ring
theorem C32 (q : ℝ) : C 3 2 q = 2 * q ^ 3 := by
  unfold C binE binP; norm_num [Finset.sum_range_succ, Nat.choose]
theorem h32 (q : ℝ) : h 3 2 q = 2 * q ^ 2 / (1 - q ^ 2) := by
  unfold h; rw [D32]; unfold binP; norm_num [Nat.choose]
theorem L32 (q : ℝ) : L 3 2 q = 2 / 3 - q + q ^ 3 / 3 := by
  rw [L_eq_sum (by norm_num) (by norm_num)]; unfold binP; norm_num [Finset.sum_range_succ, Nat.choose]; ring
theorem I32 {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) : I 3 2 q = -Real.log q - (1 - q ^ 2) / 2 := by
  unfold I
  have hz : ∀ z ∈ Set.uIcc q 1, z ≠ 0 := fun z hz => by
    rw [Set.uIcc_of_le h1] at hz; exact (h0.trans_le hz.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => Real.log z - z ^ 2 / 2)
    (fun z hz' => ?_) (Ddiv_intervalIntegrable h0 one_pos)]
  · simp; ring
  · have := hz z hz'
    refine ((Real.hasDerivAt_log this).sub ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv ?_
    rw [D32]; field_simp; ring
theorem J32 (q : ℝ) : J 3 2 q = 1 / 3 - q ^ 2 + 2 * q ^ 3 / 3 := by
  unfold J; rw [D32, L32]; ring
theorem gg32 {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) : gg 3 2 p = 2 * (1 + p + p ^ 2) / (3 * (1 + p)) := by
  unfold gg; rw [D32, L32]
  have h2 : 1 - p ≠ 0 := by linarith
  have h3 : 1 + p ≠ 0 := by linarith
  have h4 : 1 - p ^ 2 ≠ 0 := by rw [show 1 - p ^ 2 = (1 - p) * (1 + p) by ring]; exact mul_ne_zero h2 h3
  field_simp; ring
theorem gj32 (p : ℝ) : gj 3 2 1 p = (1 + p) / 2 := by unfold gj; norm_num; ring

/-- `π₀` for general `λ`, characterized by `2p²=λ(1-p²)`. -/
theorem pZero32 {lam : ℝ} (hlam : 0 < lam) :
    pZero 3 2 lam ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * pZero 3 2 lam ^ 2 = lam * (1 - pZero 3 2 lam ^ 2) := by
  have hp := pZero_spec (n := 3) (k := 2) (by norm_num) (by norm_num) hlam
  refine ⟨hp.1, ?_⟩
  have h1 := hp.2
  have h2 : 1 - pZero 3 2 lam ^ 2 ≠ 0 := by nlinarith [hp.1.1, hp.1.2]
  rwa [h32, div_eq_iff h2] at h1

end RMUA
