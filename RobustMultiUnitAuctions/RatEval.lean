import RobustMultiUnitAuctions.Illustrations
import RobustMultiUnitAuctions.LogBounds

/-!
# Exact rational evaluation of the binomial averages

Each average in Appendix A.1 is a polynomial with rational coefficients, and `I(q)` is `-log q` minus such a polynomial.
The definitions below compute these numbers in `ℚ`, and the theorems identify them with the real quantities. The numerical
claims of Section 7 are then inequalities between rational numbers, which the kernel evaluates.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

namespace RatEval

/-- Binomial coefficients along a row. -/
noncomputable def ch (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => ch N j * (N - j) / (j + 1)

theorem ch_eq (N j : ℕ) : ch N j = N.choose j := by
  induction j with
  | zero => simp [ch]
  | succ j ih => rw [ch, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos j)]

/-- Finite sums by recursion. -/
noncomputable def sm (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => sm f m + f m

theorem sm_eq (f : ℕ → ℚ) (m : ℕ) : sm f m = ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp [sm]
  | succ m ih => rw [sm, ih, sum_range_succ]

noncomputable def P (N j : ℕ) (x : ℚ) : ℚ := ch N j * x ^ j * (1 - x) ^ (N - j)
noncomputable def D (n k : ℕ) (x : ℚ) : ℚ := sm (fun j => P (n - 1) j x) k
noncomputable def A (n k : ℕ) (x : ℚ) : ℚ := k - sm (fun j => (k - j) * P n j x) k
noncomputable def C (n k : ℕ) (x : ℚ) : ℚ := k * (1 - sm (fun j => P n j x) (k + 1))
noncomputable def L (n k : ℕ) (x : ℚ) : ℚ := (k - A n k x) / n
/-- The polynomial part of `I`. -/
noncomputable def S (n k : ℕ) (x : ℚ) : ℚ := sm (fun i => D n (k + i) x / (k + i)) (n - k)

/-- Lower and upper bounds for `-log x`, from `m` halvings and `N` terms of the series. -/
noncomputable def lnLo (m N : ℕ) (x : ℚ) : ℚ :=
  m * 0.6931471803 + 2 * sm (fun i => ((1 - x * 2 ^ m) / (1 + x * 2 ^ m)) ^ (2 * i + 1) / (2 * i + 1)) N
noncomputable def lnHi (m N : ℕ) (x : ℚ) : ℚ :=
  m * 0.6931471808 + 2 * (sm (fun i => ((1 - x * 2 ^ m) / (1 + x * 2 ^ m)) ^ (2 * i + 1) / (2 * i + 1)) N +
    ((1 - x * 2 ^ m) / (1 + x * 2 ^ m)) ^ (2 * N + 1) / (1 - ((1 - x * 2 ^ m) / (1 + x * 2 ^ m)) ^ 2))

/-! ### Identification with the real quantities -/

variable {n k : ℕ}

theorem P_cast (N j : ℕ) (x : ℚ) : ((P N j x : ℚ) : ℝ) = binP N j (x : ℝ) := by
  unfold P binP; rw [ch_eq]; push_cast; rfl

theorem sum_binP (N : ℕ) (q : ℝ) : ∑ j ∈ range (N + 1), binP N j q = 1 := by
  have := (add_pow q (1 - q) N).symm
  rw [add_sub_cancel, one_pow] at this
  rw [← this]; exact Finset.sum_congr rfl fun j _ => by unfold binP; ring

theorem binE_cut (N m : ℕ) (hm : m ≤ N + 1) (g : ℕ → ℝ) (c : ℝ) (hg : ∀ j, m ≤ j → j ≤ N → g j = c) (q : ℝ) :
    binE N g q = c - ∑ j ∈ range m, (c - g j) * binP N j q := by
  have h1 : ∑ j ∈ range m, (c - g j) * binP N j q = ∑ j ∈ range (N + 1), (c - g j) * binP N j q := by
    refine Finset.sum_subset (range_mono hm) fun j hj hj' => ?_
    rw [hg j (by simpa using hj') (by simpa [Nat.lt_succ_iff] using hj)]; ring
  rw [h1]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_binP]
  unfold binE; ring

theorem D_cast (hk : 1 ≤ k) (hkn : k ≤ n) (x : ℚ) : ((D n k x : ℚ) : ℝ) = RMUA.D n k (x : ℝ) := by
  unfold D RMUA.D
  rw [binE_cut (n - 1) k (by omega) _ 0 (fun j h _ => if_neg (by omega)), sm_eq]
  push_cast
  rw [zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [P_cast, if_pos (Finset.mem_range.1 hj)]; ring

theorem A_cast (hkn : k ≤ n) (x : ℚ) : ((A n k x : ℚ) : ℝ) = RMUA.A n k (x : ℝ) := by
  unfold A RMUA.A
  rw [binE_cut n k (by omega) _ k (fun j h _ => by rw [min_eq_right h]), sm_eq]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [P_cast]; simp [(Finset.mem_range.1 hj).le]

theorem C_cast (hkn : k ≤ n) (x : ℚ) : ((C n k x : ℚ) : ℝ) = RMUA.C n k (x : ℝ) := by
  unfold C RMUA.C
  rw [binE_cut n (k + 1) (by omega) _ 1 (fun j h _ => if_pos (by omega)), sm_eq]
  push_cast
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [P_cast, if_neg (by have := Finset.mem_range.1 hj; omega)]; ring

theorem L_cast (hn : 1 ≤ n) (hkn : k ≤ n) (x : ℚ) : ((L n k x : ℚ) : ℝ) = RMUA.L n k (x : ℝ) := by
  unfold L; rw [L_eq hkn hn, ← A_cast hkn]; push_cast; rfl

/-- `I(q) = -log q - ∑_{j=k}^{n-1} D_j(q)/j`, where `D_j` is `D` for `j` units. -/
theorem I_eq_log (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    I n k q = -Real.log q - ∑ i ∈ range (n - k), RMUA.D n (k + i) q / ((k + i : ℕ) : ℝ) := by
  rw [I_of_poly (P := fun z => ∑ i ∈ range (n - k), RMUA.D n (k + i) z / ((k + i : ℕ) : ℝ)) h0 h1 fun z hz => ?_]
  · have : ∑ i ∈ range (n - k), RMUA.D n (k + i) 1 / ((k + i : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [D_one (by have := Finset.mem_range.1 hi; omega), zero_div]
    rw [this]; ring
  · have hs := HasDerivAt.fun_sum (u := range (n - k)) (A := fun i z => RMUA.D n (k + i) z / ((k + i : ℕ) : ℝ))
      (fun i _ => (hasDerivAt_D (n := n) (k := k + i) (by omega) z).div_const _)
    refine hs.congr_deriv ?_
    have hD : RMUA.D n k z = 1 - ∑ i ∈ range (n - k), binP (n - 1) (k + i) z := by
      have h2 := sum_binP (n - 1) z
      rw [show n - 1 + 1 = k + (n - k) by omega, Finset.sum_range_add] at h2
      have h3 : RMUA.D n k z = ∑ j ∈ range k, binP (n - 1) j z := by
        unfold RMUA.D
        rw [binE_cut (n - 1) k (by omega) _ 0 (fun j h _ => if_neg (by omega)), zero_sub, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]; ring
      rw [h3]; linarith
    rw [eq_div_iff hz.ne', hD, Finset.sum_mul, sub_sub_cancel_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    obtain ⟨j, hj⟩ : ∃ j, k + i = j + 1 := ⟨k + i - 1, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    rw [hj]; subst hN
    unfold dD binP
    simp only [Nat.add_sub_cancel, show N + 2 - 1 = N + 1 by omega, show N + 1 - (j + 1) = N - j by omega]
    have hc := Nat.add_one_mul_choose_eq N j
    have hc' : ((N : ℝ) + 1) * N.choose j = (N + 1).choose (j + 1) * (j + 1) := by exact_mod_cast hc
    have hj0 : ((j : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [neg_div, neg_mul, neg_inj, div_mul_eq_mul_div, div_eq_iff hj0]
    linear_combination (z ^ (j + 1) * (1 - z) ^ (N - j)) * hc'

theorem S_cast (hk : 1 ≤ k) (x : ℚ) :
    ((S n k x : ℚ) : ℝ) = ∑ i ∈ range (n - k), RMUA.D n (k + i) (x : ℝ) / ((k + i : ℕ) : ℝ) := by
  unfold S; rw [sm_eq]; push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [D_cast (by omega) (by have := Finset.mem_range.1 hi; omega)]

theorem ln_bounds (m N : ℕ) {x : ℚ} (h0 : 0 < x) (h1 : x * 2 ^ m ≤ 1) :
    ((lnLo m N x : ℚ) : ℝ) ≤ -Real.log (x : ℝ) ∧ -Real.log (x : ℝ) ≤ ((lnHi m N x : ℚ) : ℝ) := by
  refine nlog_enclose m N (by exact_mod_cast h0) (by exact_mod_cast h1) ?_ ?_
  · unfold lnLo; rw [sm_eq]; push_cast; norm_num
  · unfold lnHi; rw [sm_eq]; push_cast; norm_num

/-- Bounds for `I`. -/
noncomputable def ILo (n k m : ℕ) (x : ℚ) : ℚ := lnLo m 12 x - S n k x
noncomputable def IHi (n k m : ℕ) (x : ℚ) : ℚ := lnHi m 12 x - S n k x

theorem I_bounds (hk : 1 ≤ k) (hkn : k < n) (m : ℕ) {x : ℚ} (h0 : 0 < x) (h1 : x * 2 ^ m ≤ 1) :
    ((ILo n k m x : ℚ) : ℝ) ≤ I n k (x : ℝ) ∧ I n k (x : ℝ) ≤ ((IHi n k m x : ℚ) : ℝ) := by
  have hx1 : x ≤ 1 := by
    have : (1 : ℚ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨a, b⟩ := ln_bounds m 12 h0 h1
  rw [I_eq_log hk hkn (by exact_mod_cast h0) (by exact_mod_cast hx1), ← S_cast hk]
  unfold ILo IHi; push_cast
  constructor <;> linarith

end RatEval
end RMUA
