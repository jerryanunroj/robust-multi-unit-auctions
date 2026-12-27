import RobustMultiUnitAuctions.RatEval

/-!
# The tradeoff between the two formats (Section 3.1 and Appendix A.1)

The table for two units, three buyers and the threshold `0.6` on `[0.3,1]`, and the averaged comparison (2)
for any numbers of units and buyers and any distribution of values.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b s : ℝ}

/-- The units that high bidders do not take, `(k-j)⁺` with `j` bids at least `s`. -/
noncomputable def unclaimed (k : ℕ) (s : ℝ) (v : Fin n → ℝ) : ℝ := k - ((min (cnt (Ici s) v) k : ℕ) : ℝ)

/-- `E[unclaimed units]=k-A(q)`. -/
theorem integral_unclaimed (F : Measure ℝ) [IsProbabilityMeasure F] :
    ∫ v, unclaimed k s v ∂(iid n F) = k - A n k (wtail F s) := by
  have h := integral_cnt (n := n) F (S := Ici s) measurableSet_Ici fun j => (k : ℝ) - ((min j k : ℕ) : ℝ)
  unfold unclaimed
  rw [h]
  unfold A binE wtail
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, RatEval.sum_binP, mul_one]

/-- The expected revenue of `Vick(s)` and `Pool(s)` when values are i.i.d. draws from `F`. -/
theorem expected_revenue (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hkn : k ≤ n) {F : Measure ℝ} (hF : IsLaw a b F) :
    ∫ v, ∑ i, (lotteryAuction ha (hs.1.trans hs.2) hkn (fixedLottery s hs)).toMechanism.p v i ∂(iid n F) = RV n k b F s ∧
    ∫ v, ∑ i, (lotteryAuction ha (hs.1.trans hs.2) hkn (poolLottery s hs)).toMechanism.p v i ∂(iid n F) = RP n k a b F s := by
  constructor
  · rw [revenue_lottery ha _ hkn _ hF]; simp [fixedLottery]
  · rw [revenue_lottery ha _ hkn _ hF]; simp [poolLottery]

/-- **The averaged tradeoff (2).** If a buyer bids at least `s` with probability `q<1`, then
`E[Pool(s)-Vick(s)] = (a-sq)/(1-q) · E[unclaimed units]`. The middle expression in Appendix A.1 is `ka+(s-a)A_P(q)-sA(q)`. -/
theorem averaged_tradeoff (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hkn : k ≤ n) {F : Measure ℝ} (hF : IsLaw a b F)
    (hq : wtail F s < 1) :
    let vickRev := ∫ v, ∑ i, (lotteryAuction ha (hs.1.trans hs.2) hkn (fixedLottery s hs)).toMechanism.p v i ∂(iid n F)
    let poolRev := ∫ v, ∑ i, (lotteryAuction ha (hs.1.trans hs.2) hkn (poolLottery s hs)).toMechanism.p v i ∂(iid n F)
    poolRev - vickRev = k * a + (s - a) * AP n k (wtail F s) - s * A n k (wtail F s) ∧
    poolRev - vickRev = (a - s * wtail F s) / (1 - wtail F s) * ∫ v, unclaimed k s v ∂(iid n F) := by
  haveI := hF.prob
  intro vickRev poolRev
  obtain ⟨h1, h2⟩ := expected_revenue ha hs hkn hF
  have e : poolRev - vickRev = k * a + (s - a) * AP n k (wtail F s) - s * A n k (wtail F s) := by
    simp only [vickRev, poolRev]; rw [h1, h2]; unfold RV RP; ring
  refine ⟨e, ?_⟩
  rw [e, integral_unclaimed]
  have h3 := one_sub_mul_AP hkn (wtail F s)
  have h4 : 1 - wtail F s ≠ 0 := (sub_pos.2 hq).ne'
  rw [div_mul_eq_mul_div, eq_div_iff h4]
  linear_combination (s - a) * h3

/-- The expected number of high winners who would have won with a low bid, which is the expected number of discounts, is
`q/(1-q)` times the expected number of unclaimed units. -/
theorem expected_discounts (hkn : k ≤ n) (F : Measure ℝ) [IsProbabilityMeasure F] (hq : wtail F s < 1) :
    A n k (wtail F s) - AP n k (wtail F s) = wtail F s / (1 - wtail F s) * ∫ v, unclaimed k s v ∂(iid n F) := by
  rw [integral_unclaimed]
  have h3 := one_sub_mul_AP hkn (wtail F s)
  have h4 : 1 - wtail F s ≠ 0 := (sub_pos.2 hq).ne'
  rw [div_mul_eq_mul_div, eq_div_iff h4]
  linear_combination -h3

/-- **Which format earns more (Section 3.1).** Pooling earns more exactly when the floor exceeds `sq`, for every number of units.
At `a=0` it never earns more. -/
theorem tradeoff_sign (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hk : 1 ≤ k) (hkn : k ≤ n) {F : Measure ℝ} (hF : IsLaw a b F) :
    (wtail F s < 1 → (RV n k b F s < RP n k a b F s ↔ s * wtail F s < a) ∧ (RP n k a b F s < RV n k b F s ↔ a < s * wtail F s)) ∧
    (a = 0 → RP n k a b F s ≤ RV n k b F s) := by
  haveI := hF.prob
  have h3 := one_sub_mul_AP hkn (wtail F s)
  have h0 : 0 ≤ wtail F s := measureReal_nonneg
  have key : (1 - wtail F s) * (RP n k a b F s - RV n k b F s) = (a - s * wtail F s) * (k - A n k (wtail F s)) := by
    unfold RV RP; linear_combination (s - a) * h3
  have hL := n_mul_L hkn (hk.trans hkn) (wtail F s)
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  refine ⟨fun hq => ?_, fun h => ?_⟩
  · have h1 := sub_pos.2 hq
    have h2 : 0 < k - A n k (wtail F s) := by rw [← hL]; exact mul_pos hn (L_pos hk h0 hq)
    constructor
    · rw [← sub_pos, ← mul_pos_iff_of_pos_left h1, key, mul_pos_iff_of_pos_right h2, sub_pos]
    · constructor <;> intro h4
      · by_contra h5
        have := mul_nonneg (sub_nonneg.2 (not_lt.1 h5)) h2.le
        have := mul_neg_of_pos_of_neg h1 (sub_neg.2 h4); linarith
      · by_contra h5
        have := mul_neg_of_neg_of_pos (sub_neg.2 h4) h2
        have := mul_nonneg h1.le (sub_nonneg.2 (not_lt.1 h5)); linarith
  · subst h
    have hq1 : wtail F s ≤ 1 := measureReal_le_one
    rcases hq1.eq_or_lt with h | h
    · have h5 : AP n k 1 ≤ k := by
        unfold AP; rw [binE_one]; unfold bfun
        split_ifs with h'
        · obtain rfl : n = k := le_antisymm h' hkn
          simp
        · exact le_rfl
      have := mul_le_mul_of_nonneg_left h5 hs.1
      unfold RV RP; rw [h, A_one hkn]; linarith
    · have h1 := sub_pos.2 h
      have h2 : 0 ≤ k - A n k (wtail F s) := by rw [← hL]; exact mul_nonneg hn.le (L_nonneg h0 hq1)
      have h4 : (1 - wtail F s) * (RP n k 0 b F s - RV n k b F s) ≤ 0 := by
        rw [key]; exact mul_nonpos_of_nonpos_of_nonneg (by have := mul_nonneg hs.1 h0; linarith) h2
      by_contra h5; push Not at h5
      have := mul_pos h1 (sub_pos.2 h5); linarith

/-- **The table in Section 3.1.** Two units, three buyers, `[0.3,1]` and the threshold `0.6`. If `j≤2` bids are at least `0.6`, the
Vickrey auction earns `0.6j` at every priority order, and the pooling auction earns `0.6`, `0.7` and `0.9` on average over the
priority order for `j=0,1,2`. -/
theorem tradeoff_table {v : Fin 3 → ℝ} (hv : v ∈ box 3 (3 / 10) 1) :
    (cnt (Ici (3 / 5 : ℝ)) v ≤ 2 → ∀ π : Equiv.Perm (Fin 3),
      ∑ i, critPay (3 / 10) 1 (vickWins 2 (3 / 5) π) v i = 0.6 * cnt (Ici (3 / 5 : ℝ)) v) ∧
    (cnt (Ici (3 / 5 : ℝ)) v = 0 → (∑ π : Equiv.Perm (Fin 3), ∑ i, critPay (3 / 10) 1 (poolWins 2 (3 / 5) π) v i) / 6 = 0.6) ∧
    (cnt (Ici (3 / 5 : ℝ)) v = 1 → (∑ π : Equiv.Perm (Fin 3), ∑ i, critPay (3 / 10) 1 (poolWins 2 (3 / 5) π) v i) / 6 = 0.7) ∧
    (cnt (Ici (3 / 5 : ℝ)) v = 2 → (∑ π : Equiv.Perm (Fin 3), ∑ i, critPay (3 / 10) 1 (poolWins 2 (3 / 5) π) v i) / 6 = 0.9) := by
  have hs : (3 / 5 : ℝ) ∈ Set.Icc (3 / 10 : ℝ) 1 := by constructor <;> norm_num
  have hm : cnt (Ici (3 / 5 : ℝ)) v ≤ 2 → max (ordStat v (2 + 1) - 3 / 5) 0 = 0 := fun h => by
    refine max_eq_right ?_
    by_contra hc; push Not at hc
    have := (le_ordStat_iff v (by norm_num : 1 ≤ 2 + 1) (by norm_num) (3 / 5)).1 (by linarith)
    omega
  have hp := pool_revenue (n := 3) (k := 2) (a := 3 / 10) (b := 1) (s := 3 / 5) (by norm_num) hs (by norm_num) hv
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at hp
  refine ⟨fun h π => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [vick_revenue (by norm_num) hs (by norm_num) π hv, hm h, min_eq_left h]; norm_num
  all_goals rw [hp, hm (by omega), h]; norm_num [bfun]

end RMUA
