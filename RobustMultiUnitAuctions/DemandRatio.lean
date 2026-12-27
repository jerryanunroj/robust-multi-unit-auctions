import RobustMultiUnitAuctions.Statics

/-!
# Ratios of polynomials with increasing coefficient ratios (Appendix A.3)
-/

namespace RMUA
open Finset

/-- If the coefficient ratios `c_i/d_i` increase (stated without division) and `c_0/d_0` is strictly
smaller than some later ratio, the ratio of the two polynomials increases strictly. -/
theorem poly_ratio_lt {M : ℕ} {c a : ℕ → ℝ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hcd : ∀ i ∈ range M, ∀ j ∈ range M, i < j → c i * a j ≤ c j * a i)
    {j₀ : ℕ} (hj : j₀ ∈ range M) (h0 : 0 < j₀) (hs : c 0 * a j₀ < c j₀ * a 0) :
    (∑ i ∈ range M, c i * x ^ i) * (∑ i ∈ range M, a i * y ^ i) <
      (∑ i ∈ range M, c i * y ^ i) * ∑ i ∈ range M, a i * x ^ i := by
  have hy : 0 < y := hx.trans_lt hxy
  have key : ∀ i j, i < j → 0 ≤ y ^ j * x ^ i - x ^ j * y ^ i := fun i j hij => by
    obtain ⟨e, rfl⟩ : ∃ e, j = i + e := ⟨j - i, by omega⟩
    have : x ^ e ≤ y ^ e := pow_le_pow_left₀ hx hxy.le _
    have h2 : 0 ≤ y ^ i * x ^ i := by positivity
    rw [pow_add, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left this h2]
  have e : 2 * ((∑ i ∈ range M, c i * y ^ i) * (∑ i ∈ range M, a i * x ^ i) -
      (∑ i ∈ range M, c i * x ^ i) * ∑ i ∈ range M, a i * y ^ i) =
      ∑ i ∈ range M, ∑ j ∈ range M,
        (c j * a i - c i * a j) * (y ^ j * x ^ i - x ^ j * y ^ i) := by
    have e1 : (∑ i ∈ range M, c i * y ^ i) * (∑ i ∈ range M, a i * x ^ i) =
        ∑ i ∈ range M, ∑ j ∈ range M, c j * a i * (y ^ j * x ^ i) := by
      rw [mul_comm, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e1' : (∑ i ∈ range M, c i * y ^ i) * (∑ i ∈ range M, a i * x ^ i) =
        ∑ i ∈ range M, ∑ j ∈ range M, c i * a j * (y ^ i * x ^ j) := by
      rw [sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e2 : (∑ i ∈ range M, c i * x ^ i) * (∑ i ∈ range M, a i * y ^ i) =
        ∑ i ∈ range M, ∑ j ∈ range M, c j * a i * (x ^ j * y ^ i) := by
      rw [mul_comm, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e2' : (∑ i ∈ range M, c i * x ^ i) * (∑ i ∈ range M, a i * y ^ i) =
        ∑ i ∈ range M, ∑ j ∈ range M, c i * a j * (x ^ i * y ^ j) := by
      rw [sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [mul_sub, two_mul, two_mul]
    nth_rewrite 1 [e1]; rw [e1']; nth_rewrite 1 [e2]; rw [e2']
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have nn : ∀ i ∈ range M, ∀ j ∈ range M,
      0 ≤ (c j * a i - c i * a j) * (y ^ j * x ^ i - x ^ j * y ^ i) := by
    intro i hi j hj
    rcases lt_trichotomy i j with h | h | h
    · exact mul_nonneg (sub_nonneg.2 (hcd i hi j hj h)) (key i j h)
    · subst h; simp
    · have h1 := hcd j hj i hi h
      have h2 := key j i h
      nlinarith [mul_nonneg (sub_nonneg.2 h1) h2]
  have hM : 0 ∈ range M := by rw [mem_range] at hj ⊢; omega
  have pos : 0 < ∑ i ∈ range M, ∑ j ∈ range M,
      (c j * a i - c i * a j) * (y ^ j * x ^ i - x ^ j * y ^ i) := by
    refine sum_pos' (fun i hi => sum_nonneg (nn i hi)) ⟨0, hM, ?_⟩
    refine sum_pos' (nn 0 hM) ⟨j₀, hj, mul_pos (sub_pos.2 hs) ?_⟩
    have := pow_lt_pow_left₀ hxy hx h0.ne'
    simpa using this
  linarith

/-- Binomial probabilities as powers of the odds. -/
theorem binP_odds {n j : ℕ} (hj : j ≤ n) {q : ℝ} (hq : q < 1) :
    binP n j q = (1 - q) ^ n * (n.choose j * (q / (1 - q)) ^ j) := by
  have h : 1 - q ≠ 0 := (sub_pos.2 hq).ne'
  obtain ⟨e, rfl⟩ : ∃ e, n = j + e := ⟨n - j, by omega⟩
  unfold binP
  rw [Nat.add_sub_cancel_left, div_pow, pow_add]; field_simp

end RMUA
