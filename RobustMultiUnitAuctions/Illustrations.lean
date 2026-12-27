import RobustMultiUnitAuctions.ExampleRatio
import RobustMultiUnitAuctions.Statics

/-!
# Example 1, the introduction's example, Figure 3 and Table 2
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b s lam : ℝ}

/-! ### A single threshold -/

/-- The lottery that always uses `Pool(s)`. -/
noncomputable def poolLottery (s : ℝ) (hs : s ∈ Set.Icc a b) : Lottery a b where
  KV := 0
  KP := Measure.dirac s
  prob := by rw [zero_add]; infer_instance
  supp := by rw [zero_add, Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hs.1, hs.2]

theorem coinLaw_fixed (hs : s ∈ Set.Icc a b) : (fixedLottery s hs).coinLaw = Measure.dirac (false, s) := by
  unfold Lottery.coinLaw fixedLottery
  simp only [Measure.map_zero, add_zero]
  exact Measure.map_dirac' (by fun_prop) s
theorem coinLaw_pool (hs : s ∈ Set.Icc a b) : (poolLottery s hs).coinLaw = Measure.dirac (true, s) := by
  unfold Lottery.coinLaw poolLottery
  simp only [Measure.map_zero, zero_add]
  exact Measure.map_dirac' (by fun_prop) s

open Classical in
/-- Interim rules of an auction with a fixed format and threshold, as averages over the priority orders. -/
theorem fixed_rules (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b) (f : Bool)
    (h : ℓ.coinLaw = Measure.dirac (f, s)) (v : Fin n → ℝ) (i : Fin n) :
    (lotteryAuction ha hab hkn ℓ).toMechanism.x v i =
      (∑ π : Equiv.Perm (Fin n), if lotteryWins k ((f, s), π) v i then (1 : ℝ) else 0) / n.factorial ∧
    (lotteryAuction ha hab hkn ℓ).toMechanism.p v i =
      (∑ π : Equiv.Perm (Fin n), critPay a b (lotteryWins k ((f, s), π)) v i) / n.factorial := by
  have hS : MeasurableSet {ω : (Bool × ℝ) × Equiv.Perm (Fin n) | lotteryWins k ω v i} :=
    (measurable_id.prodMk measurable_const : Measurable fun ω => (ω, v)) (measurableSet_lotteryWins i)
  have hP : Measurable fun ω : (Bool × ℝ) × Equiv.Perm (Fin n) => critPay a b (lotteryWins k ω) v i :=
    (measurable_critPay hab measurableSet_lotteryWins monoRule_lottery i).comp
      (measurable_id.prodMk measurable_const : Measurable fun ω : (Bool × ℝ) × Equiv.Perm (Fin n) => (ω, v))
  constructor
  · change (ℓ.coinLaw.prod (permLaw n)).real {ω | lotteryWins k ω v i} = _
    rw [h, Measure.dirac_prod, map_measureReal_apply measurable_prodMk_left hS, ← integral_permLaw,
      ← integral_indicator_one (measurable_prodMk_left hS)]
    refine integral_congr_ae (Eventually.of_forall fun π => ?_)
    simp [Set.indicator]
  · change ∫ ω, critPay a b (lotteryWins k ω) v i ∂(ℓ.coinLaw.prod (permLaw n)) = _
    rw [h, Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable hP.aestronglyMeasurable, ← integral_permLaw]

/-! ### Example 1 -/

/-- Buyer `0` bids `t` against rivals who bid `0.8` and `0.45`. -/
noncomputable def ex1 (t : ℝ) : Fin 3 → ℝ := ![t, 0.8, 0.45]

theorem ex1_box {t : ℝ} (ht : t ∈ Set.Icc (0.3 : ℝ) 1) : ex1 t ∈ box 3 0.3 1 := by
  intro i; fin_cases i
  · exact ht
  · constructor <;> norm_num [ex1]
  · constructor <;> norm_num [ex1]

theorem ex1_two (t : ℝ) : ex1 t 2 = 0.45 := rfl

theorem ex1_update (t z : ℝ) : Function.update (ex1 t) 0 z = ex1 z := by
  ext i; fin_cases i <;> simp [ex1]

private theorem hs06 : (0.6 : ℝ) ∈ Set.Icc (0.3 : ℝ) 1 := by constructor <;> norm_num

theorem sInf_from {W : ℝ → Prop} {s : ℝ} (hs : s ∈ Set.Icc (0.3 : ℝ) 1) (h1 : ∀ t ∈ Set.Icc (0.3 : ℝ) 1, s ≤ t → W t)
    (h2 : ∀ t ∈ Set.Icc (0.3 : ℝ) 1, t < s → ¬ W t) : sInf {t | t ∈ Set.Icc (0.3 : ℝ) 1 ∧ W t} = s := by
  have : {t | t ∈ Set.Icc (0.3 : ℝ) 1 ∧ W t} = Set.Icc s 1 := by
    ext t; constructor
    · rintro ⟨ht, hw⟩; exact ⟨not_lt.1 fun h => h2 t ht h hw, ht.2⟩
    · intro ht; exact ⟨⟨hs.1.trans ht.1, ht.2⟩, h1 t ⟨hs.1.trans ht.1, ht.2⟩ ht.1⟩
  rw [this, csInf_Icc hs.2]

theorem ex1_vick (t : ℝ) (π : Equiv.Perm (Fin 3)) : vickWins 2 0.6 π (ex1 t) 0 ↔ 0.6 ≤ t := by
  classical
  unfold vickWins
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [Finset.card_filter, Fin.sum_univ_three]
  have h0 : ¬ beats (ex1 t) π 0 0 := beats_irrefl _ _ _
  have h2 : ¬ (0.6 ≤ ex1 t 2) := by rw [ex1_two]; norm_num
  simp only [h0, h2, and_false, false_and, if_false]
  split_ifs <;> norm_num

theorem ex1_pool (t : ℝ) (π : Equiv.Perm (Fin 3)) : poolWins 2 0.6 π (ex1 t) 0 ↔ 0.6 ≤ t ∨ π 0 < π 2 := by
  classical
  unfold poolWins
  rw [ex1_vick]
  rcases le_or_gt 0.6 t with h | h
  · simp [h]
  · have e1 : #{j | 0.6 ≤ ex1 t j} = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      have h0 : ¬ (0.6 ≤ ex1 t 0) := not_le.2 h
      have h1 : 0.6 ≤ ex1 t 1 := by norm_num [ex1]
      have h2 : ¬ (0.6 ≤ ex1 t 2) := by rw [ex1_two]; norm_num
      simp only [h0, h1, h2, if_false, if_true]
    have e2 : #{j | ex1 t j < 0.6 ∧ π j < π 0} = if π 2 < π 0 then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_three]
      have h1 : ¬ (ex1 t 1 < 0.6) := by norm_num [ex1]
      have h2 : ex1 t 2 < 0.6 := by rw [ex1_two]; norm_num
      simp only [h1, h2, lt_irrefl, and_false, false_and, true_and, if_false, zero_add]
    rw [e1, e2]
    have hne : π 2 ≠ π 0 := fun h' => absurd (π.injective h') (by decide)
    have h0 : ex1 t 0 < 0.6 := h
    simp only [not_le.2 h, h0, true_and, false_or]
    split_ifs with h3
    · simp [not_lt.2 h3.le]
    · simp [lt_of_le_of_ne (not_lt.1 h3) hne.symm]

theorem sum_perm3 (x y : ℝ) : ∑ π : Equiv.Perm (Fin 3), (if π 0 < π 2 then x else y) = 3 * x + 3 * y := by
  have h1 : #{π : Equiv.Perm (Fin 3) | π 0 < π 2} = 3 := by decide
  have h2 : #{π : Equiv.Perm (Fin 3) | ¬ π 0 < π 2} = 3 := by decide
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h1, h2]; simp

/-- **Example 1 and Figure 1.** On `[0.3,1]` with `s=0.6` and rival bids `0.8`, `0.45`: the allocation probability and
expected payment of a buyer as functions of her bid `t` in `Vick(s)` and `Pool(s)`. In particular a buyer of value `0.7`
pays `0.6` in the first and `0.45=(0.3+0.6)/2` in the second, and if she were charged `0.6` for sure in the second auction
then a low bid would raise her utility from `0.1` to `0.2`. -/
theorem example1 :
    let V := (vick 3 2 (a := 0.3) (b := 1) (by norm_num) (by norm_num) (by norm_num) 0.6 hs06).toMechanism
    let P := (lotteryAuction (n := 3) (k := 2) (a := 0.3) (b := 1) (by norm_num) (by norm_num) (by norm_num)
      (poolLottery 0.6 hs06)).toMechanism
    (∀ t ∈ Set.Ico (0.3 : ℝ) 0.6, V.x (ex1 t) 0 = 0 ∧ V.p (ex1 t) 0 = 0 ∧ P.x (ex1 t) 0 = 1 / 2 ∧ P.p (ex1 t) 0 = 0.15) ∧
    (∀ t ∈ Set.Icc (0.6 : ℝ) 1, V.x (ex1 t) 0 = 1 ∧ V.p (ex1 t) 0 = 0.6 ∧ P.x (ex1 t) 0 = 1 ∧ P.p (ex1 t) 0 = 0.45) ∧
    P.p (ex1 0.7) 0 = (0.3 + 0.6) / 2 ∧
    (0.7 * P.x (ex1 0.7) 0 - 0.6 = 0.1 ∧ ∀ t ∈ Set.Ico (0.3 : ℝ) 0.6, 0.7 * P.x (ex1 t) 0 - P.p (ex1 t) 0 = 0.2) := by
  classical
  intro V P
  have hV := fun t => fixed_rules (n := 3) (k := 2) (a := 0.3) (b := 1) (by norm_num) (by norm_num) (by norm_num)
    (fixedLottery 0.6 hs06) false (coinLaw_fixed hs06) (ex1 t) 0
  have hP := fun t => fixed_rules (n := 3) (k := 2) (a := 0.3) (b := 1) (by norm_num) (by norm_num) (by norm_num)
    (poolLottery 0.6 hs06) true (coinLaw_pool hs06) (ex1 t) 0
  have h30 : (0.3 : ℝ) ∈ Set.Icc (0.3 : ℝ) 1 := by constructor <;> norm_num
  have f3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have cV : ∀ t π, critPay 0.3 1 (vickWins 2 0.6 π) (ex1 t) 0 = if 0.6 ≤ t then 0.6 else 0 := fun t π => by
    unfold critPay
    simp only [ex1_update, ex1_vick]
    split_ifs
    · exact sInf_from hs06 (fun t _ h => h) (fun t _ h => not_le.2 h)
    · rfl
  have cP : ∀ t (π : Equiv.Perm (Fin 3)), critPay 0.3 1 (poolWins 2 0.6 π) (ex1 t) 0 =
      if π 0 < π 2 then 0.3 else if 0.6 ≤ t then 0.6 else 0 := fun t π => by
    unfold critPay
    simp only [ex1_update, ex1_pool]
    by_cases h1 : π 0 < π 2
    · simp only [h1, or_true, if_true]
      exact sInf_from h30 (fun t _ _ => trivial) (fun t ht h => absurd ht.1 (not_le.2 h))
    · simp only [h1, or_false, if_false]
      split_ifs
      · exact sInf_from hs06 (fun t _ h => h) (fun t _ h => not_le.2 h)
      · rfl
  have xV : ∀ t, V.x (ex1 t) 0 = if 0.6 ≤ t then 1 else 0 := fun t => by
    change (vick 3 2 (a := 0.3) (b := 1) _ _ _ 0.6 hs06).toMechanism.x (ex1 t) 0 = _
    unfold vick; rw [(hV t).1, f3]
    simp only [lotteryWins_false, ex1_vick, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    split_ifs <;> norm_num [Nat.factorial]
  have pV : ∀ t, V.p (ex1 t) 0 = if 0.6 ≤ t then 0.6 else 0 := fun t => by
    change (vick 3 2 (a := 0.3) (b := 1) _ _ _ 0.6 hs06).toMechanism.p (ex1 t) 0 = _
    unfold vick; rw [(hV t).2, f3]
    simp only [lotteryWins_false, cV, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    split_ifs <;> norm_num [Nat.factorial]
  have xP : ∀ t, P.x (ex1 t) 0 = if 0.6 ≤ t then 1 else 1 / 2 := fun t => by
    refine ((hP t).1).trans ?_
    rw [f3]
    simp only [lotteryWins_true, ex1_pool]
    by_cases h : 0.6 ≤ t
    · simp only [h, true_or, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      norm_num [Nat.factorial]
    · simp only [h, false_or, if_false]
      rw [sum_perm3]; norm_num
  have pP : ∀ t, P.p (ex1 t) 0 = if 0.6 ≤ t then 0.45 else 0.15 := fun t => by
    refine ((hP t).2).trans ?_
    rw [f3]
    simp only [lotteryWins_true, cP]
    rw [sum_perm3]
    split_ifs <;> norm_num
  have lo : ∀ t ∈ Set.Ico (0.3 : ℝ) 0.6, ¬ (0.6 ≤ t) := fun t ht => not_le.2 ht.2
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [xV, pV, xP, pP]; simp only [lo t ht, if_false, and_self]
  · rw [xV, pV, xP, pP]; simp only [ht.1, if_true, and_self]
  · rw [pP]; norm_num
  · rw [xP]; norm_num
  · rw [xP, pP]; simp only [lo t ht, if_false]; norm_num

/-! ### The three buyers of the introduction -/

theorem perm3_first : ∀ π : Equiv.Perm (Fin 3), (π 1 < π 0 ∧ π 2 < π 0) ∨ ¬ (π 1 < π 0 ∧ π 2 < π 0) := fun _ => em _

/-- **Section 1.** Two units, three buyers, no reserve. A buyer at the floor `a` who faces two floor bids wins with
probability `2/3`; facing one high bid `h` and one floor bid she wins with probability `1/2`. -/
theorem intro_three_buyers (ha : 0 ≤ a) {hi : ℝ} (hh : a < hi) (hb : hi ≤ b) :
    let M := (vick 3 2 ha (hh.le.trans hb) (by norm_num) a ⟨le_rfl, hh.le.trans hb⟩).toMechanism
    M.x ![a, a, a] 0 = 2 / 3 ∧ M.x ![a, hi, a] 0 = 1 / 2 := by
  classical
  intro M
  have hV := fun v => (fixed_rules (n := 3) (k := 2) ha (hh.le.trans hb) (by norm_num)
    (fixedLottery a ⟨le_rfl, hh.le.trans hb⟩) false (coinLaw_fixed _) v 0).1
  have f3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  constructor
  · refine (hV _).trans ?_
    rw [f3]
    have e : ∀ π : Equiv.Perm (Fin 3), lotteryWins 2 ((false, a), π) ![a, a, a] 0 ↔ ¬ (π 1 < π 0 ∧ π 2 < π 0) := fun π => by
      rw [lotteryWins_false]; unfold vickWins beats
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, le_refl, lt_irrefl, true_and, false_or, and_false, if_false, zero_add]
      by_cases h1 : π 1 < π 0 <;> by_cases h2 : π 2 < π 0 <;> simp [h1, h2]
    simp only [e]
    have h1 : #{π : Equiv.Perm (Fin 3) | ¬ (π 1 < π 0 ∧ π 2 < π 0)} = 4 := by decide
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h1]; norm_num
  · refine (hV _).trans ?_
    rw [f3]
    have e : ∀ π : Equiv.Perm (Fin 3), lotteryWins 2 ((false, a), π) ![a, hi, a] 0 ↔ ¬ π 2 < π 0 := fun π => by
      rw [lotteryWins_false]; unfold vickWins beats
      rw [Finset.card_filter, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, le_refl, lt_irrefl, true_and, false_or, and_false, if_false, zero_add,
        hh, hh.le, true_or, if_true]
      by_cases h2 : π 2 < π 0 <;> simp [h2]
    simp only [e]
    have h1 : #{π : Equiv.Perm (Fin 3) | ¬ π 2 < π 0} = 3 := by decide
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h1]; norm_num

/-! ### Figure 3 -/

theorem I_of_poly {n k : ℕ} {P : ℝ → ℝ} {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1)
    (hP : ∀ z, 0 < z → HasDerivAt P ((D n k z - 1) / z) z) : I n k q = -Real.log q + (P 1 - P q) := by
  have hz : ∀ z ∈ Set.uIcc q 1, 0 < z := fun z hz => by
    rw [Set.uIcc_of_le h1] at hz; exact h0.trans_le hz.1
  unfold I
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => Real.log z + P z)
    (fun z hz' => ?_) (Ddiv_intervalIntegrable h0 one_pos)]
  · simp; ring
  · have := hz z hz'
    refine ((Real.hasDerivAt_log this.ne').add (hP z this)).congr_deriv ?_
    field_simp; ring

theorem I83 : I 8 3 (1 / 5) = -Real.log (1 / 5) - 67868 / 65625 := by
  rw [I_of_poly (P := fun z => -15 * z ^ 7 / 7 + 35 * z ^ 6 / 3 - 126 * z ^ 5 / 5 + 105 * z ^ 4 / 4 - 35 * z ^ 3 / 3)
    (by norm_num) (by norm_num) (fun z hz => ?_)]
  · norm_num; ring
  · refine (((((((hasDerivAt_pow 7 z).const_mul (-15)).div_const 7).add (((hasDerivAt_pow 6 z).const_mul 35).div_const 3)).sub
      (((hasDerivAt_pow 5 z).const_mul 126).div_const 5)).add (((hasDerivAt_pow 4 z).const_mul 105).div_const 4)).sub
      (((hasDerivAt_pow 3 z).const_mul 35).div_const 3)).congr_deriv ?_
    unfold D binE binP
    rw [eq_div_iff hz.ne']
    norm_num [Finset.sum_range_succ, Nat.choose]; ring

theorem I84 : I 8 4 (1 / 5) = -Real.log (1 / 5) - 82052 / 109375 := by
  rw [I_of_poly (P := fun z => 20 * z ^ 7 / 7 - 35 * z ^ 6 / 3 + 84 * z ^ 5 / 5 - 35 * z ^ 4 / 4)
    (by norm_num) (by norm_num) (fun z hz => ?_)]
  · norm_num; ring
  · refine ((((((hasDerivAt_pow 7 z).const_mul 20).div_const 7).sub (((hasDerivAt_pow 6 z).const_mul 35).div_const 3)).add
      (((hasDerivAt_pow 5 z).const_mul 84).div_const 5)).sub (((hasDerivAt_pow 4 z).const_mul 35).div_const 4)).congr_deriv ?_
    unfold D binE binP
    rw [eq_div_iff hz.ne']
    norm_num [Finset.sum_range_succ, Nat.choose]; ring

theorem I85 : I 8 5 (1 / 5) = -Real.log (1 / 5) - 11124 / 21875 := by
  rw [I_of_poly (P := fun z => -15 * z ^ 7 / 7 + 35 * z ^ 6 / 6 - 21 * z ^ 5 / 5)
    (by norm_num) (by norm_num) (fun z hz => ?_)]
  · norm_num; ring
  · refine (((((hasDerivAt_pow 7 z).const_mul (-15)).div_const 7).add (((hasDerivAt_pow 6 z).const_mul 35).div_const 6)).sub
      (((hasDerivAt_pow 5 z).const_mul 21).div_const 5)).congr_deriv ?_
    unfold D binE binP
    rw [eq_div_iff hz.ne']
    norm_num [Finset.sum_range_succ, Nat.choose]; ring

/-- Where the cutoffs for eight buyers lie relative to `0.2`. -/
theorem cuts8 : aHigh 8 3 1 < 1 / 5 ∧ aLow 8 4 1 < 1 / 5 ∧ 1 / 5 < aHigh 8 4 1 ∧ 1 / 5 < aLow 8 5 1 := by
  have m5 : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hr := aHigh_spec (n := 8) (k := 3) (by norm_num) (by norm_num) one_pos
    have h := hr.2
    rw [one_mul] at h
    rw [← (HP_strictAntiOn (n := 8) (k := 3) (by norm_num) (by norm_num)).lt_iff_gt m5 hr.1, h]
    unfold HP; rw [div_lt_one (J_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))]
    unfold J; rw [I83, L_eq_sum (by norm_num) (by norm_num)]; unfold D binE binP
    norm_num [Finset.sum_range_succ, Nat.choose]; linarith [ln_fifth.2]
  · have hr := aLow_spec (n := 8) (k := 4) (by norm_num) (by norm_num) one_pos
    have h := hr.2
    rw [one_mul] at h
    rw [← (HV_strictAntiOn (n := 8) (k := 4) (by norm_num) (by norm_num)).lt_iff_gt m5 hr.1, h]
    unfold HV; rw [div_lt_one (D_pos (by norm_num) (by norm_num) (by norm_num))]
    rw [I84]; unfold D binE binP
    norm_num [Finset.sum_range_succ, Nat.choose]; linarith [ln_fifth.2]
  · have hr := aHigh_spec (n := 8) (k := 4) (by norm_num) (by norm_num) one_pos
    have h := hr.2
    rw [one_mul] at h
    rw [← (HP_strictAntiOn (n := 8) (k := 4) (by norm_num) (by norm_num)).lt_iff_gt hr.1 m5, h]
    unfold HP; rw [one_lt_div (J_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))]
    unfold J; rw [I84, L_eq_sum (by norm_num) (by norm_num)]; unfold D binE binP
    norm_num [Finset.sum_range_succ, Nat.choose]; linarith [ln_fifth.1]
  · have hr := aLow_spec (n := 8) (k := 5) (by norm_num) (by norm_num) one_pos
    have h := hr.2
    rw [one_mul] at h
    rw [← (HV_strictAntiOn (n := 8) (k := 5) (by norm_num) (by norm_num)).lt_iff_gt hr.1 m5, h]
    unfold HV; rw [one_lt_div (D_pos (by norm_num) (by norm_num) (by norm_num))]
    rw [I85]; unfold D binE binP
    norm_num [Finset.sum_range_succ, Nat.choose]; linarith [ln_fifth.1]

/-- **Figure 3** (`n=8`, `λ=1`, `a=0.2`). The optimal auction only pools for `k≤3`, uses both formats for `k=4`, and uses
only a reserve for `5≤k≤7`. -/
theorem figure3 {k : ℕ} (hk : 1 ≤ k) (hkn : k < 8) {S : Set ℝ}
    (hS : FormatRule 8 k 1 (xOpt 8 k 1 (1 / 5)) (cOpt 8 k 1 (1 / 5)) S) :
    let ℓ := thrLottery (thrHyp_opt (a := 1 / 5) hk hkn one_pos (by norm_num)) hS
    (k ≤ 3 → ℓ.KV = 0) ∧ (k = 4 → ℓ.KV ≠ 0 ∧ ℓ.KP ≠ 0) ∧ (5 ≤ k → ℓ.KP = 0) := by
  intro ℓ
  obtain ⟨f1, f2, f3⟩ := theorem1_formats (a := 1 / 5) hk hkn one_pos (by norm_num) hS
  obtain ⟨c1, c2, c3, c4⟩ := cuts8
  have r1 := (prop3_k (n := 8) (k := 1) (lam := 1) (by norm_num) (by norm_num) one_pos).2
  have r2 := (prop3_k (n := 8) (k := 2) (lam := 1) (by norm_num) (by norm_num) one_pos).2
  have r5 := (prop3_k (n := 8) (k := 5) (lam := 1) (by norm_num) (by norm_num) one_pos).1
  have r6 := (prop3_k (n := 8) (k := 6) (lam := 1) (by norm_num) (by norm_num) one_pos).1
  refine ⟨fun h => f2 ?_, fun h => ?_, fun h => f1 ?_⟩
  · interval_cases k
    · exact ((r1.trans r2).trans c1).le
    · exact (r2.trans c1).le
    · exact c1.le
  · subst h; exact (f3 c2 c3).2
  · interval_cases k
    · exact c4.le
    · exact (c4.trans r5).le
    · exact ((c4.trans r5).trans r6).le

/-! ### Table 2 -/

/-- **Table 2** (when an auction restriction is strictly costly), for all `1≤k<n`. The first block concerns
`λ`-regret, for every `λ>0`; the second concerns the ratio, with cutoffs that depend on `n` and `k` only. -/
theorem table2 (hk : 1 ≤ k) (hkn : k < n) :
    (∀ (lam a : ℝ), 0 < lam → a ∈ Set.Ioo (0 : ℝ) 1 →
      (value lam (univ : Set (Mechanism n k a 1)) < value lam (mandatory n k a 1) ↔ a < aHigh n k lam) ∧
      (value lam (univ : Set (Mechanism n k a 1)) < value lam (standard n k a 1) ↔ aLow n k lam < a) ∧
      (value lam (standard n k a 1) < value lam (randReserve n k a 1) ↔ 1 < k ∧ aLow n k lam < a ∧ a < aS n k lam) ∧
      (value lam (randReserve n k a 1) < value lam (detReserve n k a 1) ↔ a < aZero n k lam) ∧
      (value lam (detReserve n k a 1) < value lam (noReserve n k a 1) ↔ a < aF n k lam)) ∧
    ∃ τ τ₀ τₛ : ℝ, τ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < τ₀ ∧ τ₀ ≤ τₛ ∧ τₛ < 1 ∧ ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (ratio (mandatory n k a 1) < ratio (univ : Set (Mechanism n k a 1)) ↔ a < τ) ∧
      ratio (standard n k a 1) < ratio (univ : Set (Mechanism n k a 1)) ∧
      (ratio (randReserve n k a 1) < ratio (standard n k a 1) ↔ 1 < k ∧ a < τₛ) ∧
      (ratio (detReserve n k a 1) < ratio (randReserve n k a 1) ↔ a < τ₀) ∧
      ratio (noReserve n k a 1) = ratio (detReserve n k a 1) := by
  constructor
  · intro lam a hlam ha
    have h5 := theorem5 (n := n) (k := k) (lam := lam) (a := a) hk hkn hlam ha.1.le ha.2
    have h4 := (theorem3 hk hkn hlam).2.2.2.2.2 a ha.1.le ha.2
    have hlow : a ≤ aLow n k lam → value lam (univ : Set (Mechanism n k a 1)) = value lam (standard n k a 1) := fun h => by
      refine le_antisymm (value_mono (subset_univ _)) ?_
      rw [← (three_two_gains_regret_low hk hkn hlam ha.1.le h).1]
      exact value_mono (randReserve_subset hk)
    refine ⟨(corollary1 hk hkn hlam ha.1.le ha.2).2.2, ⟨fun h => ?_, theorem2_standard hk hkn hlam ha.1.le ha.2⟩,
      ⟨fun h => ?_, fun h => ((h5.2.1 h.1).2.1 h.2.1 h.2.2).2⟩, h4.2.2.2, ?_⟩
    · by_contra hc
      exact h.ne (hlow (not_lt.1 hc))
    · have hk1 : 1 < k := by
        by_contra hc
        exact h.ne (h5.1 (by omega))
      refine ⟨hk1, ?_, ?_⟩
      · by_contra hc; exact h.ne ((h5.2.1 hk1).1 (not_lt.1 hc)).2
      · by_contra hc; exact h.ne ((h5.2.1 hk1).2.2 (not_lt.1 hc)).2.1
    · rw [h4.1, noReserve_value hk hkn hlam ha.1.le ha.2, EReal.coe_lt_coe_iff, min_lt_iff, or_iff_left (lt_irrefl _),
        ← not_le, Va_le_Vf_iff hk hkn hlam, not_le]
  · obtain ⟨τ, hτ, -, -, h6⟩ := theorem6 (n := n) (k := k) hk hkn
    obtain ⟨τ₀, τₛ, t0, t1, t2, hall, h1, h2⟩ := proposition6 (n := n) (k := k) hk hkn
    refine ⟨τ, τ₀, τₛ, hτ, t0, t1, t2, fun a ha => ?_⟩
    obtain ⟨β, -, q1, -, -, -, -, -, q2, q3⟩ := h6 a ha.1 ha.2
    obtain ⟨α, -, -, r1, -, -, r2, -⟩ := hall a ha
    refine ⟨by rw [q1]; exact q3, by rw [q1]; exact q2, ⟨fun h => ?_, fun h => ((h2 h.1).2 a ha).2 h.2⟩, ⟨fun h => ?_, fun h => ?_⟩, r1.symm⟩
    · have hk1 : 1 < k := by
        by_contra hc
        exact h.ne ((h1 (by omega)).2 a ha).symm
      exact ⟨hk1, ((h2 hk1).2 a ha).1 h⟩
    · by_contra hc
      rw [r1] at h
      exact h.ne (r2.2 (not_lt.1 hc)).symm
    · refine lt_of_le_of_ne (biSup_mono fun _ hM => detReserve_subset hM) fun he => ?_
      rw [r1] at he
      exact absurd (r2.1 he.symm) (not_le.2 h)

end RMUA
