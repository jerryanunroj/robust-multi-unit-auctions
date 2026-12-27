import RobustMultiUnitAuctions.ThreeTwo

/-!
# Rational enclosures of the logarithms used in the numerical statements

Each bound is checked by the kernel from the series bounds `nlog_lo`, `nlog_hi` and Mathlib's bounds for `log 2`.
-/

namespace RMUA

theorem nlog_scale {q : ℝ} (h0 : 0 < q) (m : ℕ) : -Real.log q = m * Real.log 2 + -Real.log (q * 2 ^ m) := by
  rw [Real.log_mul h0.ne' (by positivity), Real.log_pow]; ring

theorem nlog_enclose {q lo hi : ℝ} (m N : ℕ) (h0 : 0 < q) (h1 : q * 2 ^ m ≤ 1)
    (hlo : lo ≤ m * 0.6931471803 + 2 * ∑ i ∈ Finset.range N, ((1 - q * 2 ^ m) / (1 + q * 2 ^ m)) ^ (2 * i + 1) / (2 * i + 1))
    (hhi : m * 0.6931471808 + 2 * (∑ i ∈ Finset.range N, ((1 - q * 2 ^ m) / (1 + q * 2 ^ m)) ^ (2 * i + 1) / (2 * i + 1) +
      ((1 - q * 2 ^ m) / (1 + q * 2 ^ m)) ^ (2 * N + 1) / (1 - ((1 - q * 2 ^ m) / (1 + q * 2 ^ m)) ^ 2)) ≤ hi) :
    lo ≤ -Real.log q ∧ -Real.log q ≤ hi := by
  have hq : 0 < q * 2 ^ m := by positivity
  rw [nlog_scale h0 m]
  have a1 := nlog_lo hq h1 N
  have a2 := nlog_hi hq h1 N
  have b1 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m)
  have b2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) m)
  constructor <;> linarith

theorem ln_r1 : (141079198 / 100000000 : ℝ) ≤ -Real.log (4879 / 20000) ∧
    -Real.log (4879 / 20000) ≤ 141079200 / 100000000 :=
  nlog_enclose 2 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_r2 : (141038215 / 100000000 : ℝ) ≤ -Real.log (4881 / 20000) ∧
    -Real.log (4881 / 20000) ≤ 141038216 / 100000000 :=
  nlog_enclose 2 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_rho1 : (94045535 / 100000000 : ℝ) ≤ -Real.log (7809 / 20000) ∧
    -Real.log (7809 / 20000) ≤ 94045537 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_rho2 : (94019927 / 100000000 : ℝ) ≤ -Real.log (7811 / 20000) ∧
    -Real.log (7811 / 20000) ≤ 94019928 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_d3 : (120397280 / 100000000 : ℝ) ≤ -Real.log (3 / 10) ∧
    -Real.log (3 / 10) ≤ 120397281 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_sw1 : (104452190 / 100000000 : ℝ) ≤ -Real.log (17593 / 50000) ∧
    -Real.log (17593 / 50000) ≤ 104452192 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_sw2 : (104446506 / 100000000 : ℝ) ≤ -Real.log (8797 / 25000) ∧
    -Real.log (8797 / 25000) ≤ 104446508 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_p1 : (25177273 / 100000000 : ℝ) ≤ -Real.log (3887107 / 5000000) ∧
    -Real.log (3887107 / 5000000) ≤ 25177274 / 100000000 :=
  nlog_enclose 0 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_p2 : (25177247 / 100000000 : ℝ) ≤ -Real.log (971777 / 1250000) ∧
    -Real.log (971777 / 1250000) ≤ 25177248 / 100000000 :=
  nlog_enclose 0 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_x1 : (139783671 / 100000000 : ℝ) ≤ -Real.log (247131 / 1000000) ∧
    -Real.log (247131 / 1000000) ≤ 139783673 / 100000000 :=
  nlog_enclose 2 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_x2 : (139782862 / 100000000 : ℝ) ≤ -Real.log (247133 / 1000000) ∧
    -Real.log (247133 / 1000000) ≤ 139782863 / 100000000 :=
  nlog_enclose 2 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_pr1 : (70982955 / 100000000 : ℝ) ≤ -Real.log (30733 / 62500) ∧
    -Real.log (30733 / 62500) ≤ 70982957 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_pr2 : (70982752 / 100000000 : ℝ) ≤ -Real.log (491729 / 1000000) ∧
    -Real.log (491729 / 1000000) ≤ 70982754 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_tau1 : (155187679 / 100000000 : ℝ) ≤ -Real.log (4237 / 20000) ∧
    -Real.log (4237 / 20000) ≤ 155187681 / 100000000 :=
  nlog_enclose 2 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_tau2 : (155140487 / 100000000 : ℝ) ≤ -Real.log (4239 / 20000) ∧
    -Real.log (4239 / 20000) ≤ 155140489 / 100000000 :=
  nlog_enclose 2 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_pl1 : (79850769 / 100000000 : ℝ) ≤ -Real.log (9 / 20) ∧
    -Real.log (9 / 20) ≤ 79850770 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_pl2 : (69314717 / 100000000 : ℝ) ≤ -Real.log (1 / 2) ∧
    -Real.log (1 / 2) ≤ 69314719 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_d01 : (460517018 / 100000000 : ℝ) ≤ -Real.log (1 / 100) ∧
    -Real.log (1 / 100) ≤ 460517019 / 100000000 :=
  nlog_enclose 6 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_fifth : (160943790 / 100000000 : ℝ) ≤ -Real.log (1 / 5) ∧
    -Real.log (1 / 5) ≤ 160943792 / 100000000 :=
  nlog_enclose 2 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_y1 : (131674278 / 100000000 : ℝ) ≤ -Real.log (59545135829449 / 222177675000000) ∧
    -Real.log (59545135829449 / 222177675000000) ≤ 131674280 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_y2 : (131674268 / 100000000 : ℝ) ≤ -Real.log (3721571787729 / 13886106250000) ∧
    -Real.log (3721571787729 / 13886106250000) ≤ 131674270 / 100000000 :=
  nlog_enclose 1 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_yr1 : (145921651 / 100000000 : ℝ) ≤ -Real.log (6771579789 / 29135312500) ∧
    -Real.log (6771579789 / 29135312500) ≤ 145921652 / 100000000 :=
  nlog_enclose 2 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_yr2 : (145921603 / 100000000 : ℝ) ≤ -Real.log (1733526409441 / 7458645000000) ∧
    -Real.log (1733526409441 / 7458645000000) ≤ 145921605 / 100000000 :=
  nlog_enclose 2 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_yl1 : (487990955 / 100000000 : ℝ) ≤ -Real.log (661 / 87000) ∧
    -Real.log (661 / 87000) ≤ 487990957 / 100000000 :=
  nlog_enclose 7 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
theorem ln_yl2 : (485648461 / 100000000 : ℝ) ≤ -Real.log (7 / 900) ∧
    -Real.log (7 / 900) ≤ 485648462 / 100000000 :=
  nlog_enclose 7 10 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

end RMUA
