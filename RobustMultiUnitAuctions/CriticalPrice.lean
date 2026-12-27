import RobustMultiUnitAuctions.Model

/-!
# Winning rules with critical payments

Given coins and a winning rule that is monotone in each buyer's own report, a winner pays the infimum
of her winning reports in `[a,b]` and losers pay zero. The resulting auction satisfies the DSIC and IR conditions of Section 2.1 for
*every* realization of the coins.
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a b : ℝ}

open scoped Classical in
/-- Critical payment: a winner pays the infimum of her winning reports in `[a,b]`, losers pay zero. -/
noncomputable def critPay (a b : ℝ) (W : (Fin n → ℝ) → Fin n → Prop) (v : Fin n → ℝ) (i : Fin n) :
    ℝ := if W v i then sInf {t | t ∈ Set.Icc a b ∧ W (Function.update v i t) i} else 0

/-- Monotonicity of a winning rule in own reports from `[a,b]`. -/
def MonoRule (a b : ℝ) (W : (Fin n → ℝ) → Fin n → Prop) : Prop :=
  ∀ v i, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
    W (Function.update v i s) i → W (Function.update v i t) i

section
variable {W : (Fin n → ℝ) → Fin n → Prop}

theorem critSet_bddBelow (v : Fin n → ℝ) (i : Fin n) :
    BddBelow {t | t ∈ Set.Icc a b ∧ W (Function.update v i t) i} := ⟨a, fun _ ht => ht.1.1⟩

/-- Utility of a buyer with value `t` who reports `z`. -/
theorem crit_ic {v : Fin n → ℝ} (hW : MonoRule a b W) (hv : v ∈ box n a b) (i : Fin n) {z : ℝ}
    (hz : z ∈ Set.Icc a b) :
    v i * Set.indicator {j | W (Function.update v i z) j} (fun _ => (1 : ℝ)) i
        - critPay a b W (Function.update v i z) i
      ≤ v i * Set.indicator {j | W v j} (fun _ => (1 : ℝ)) i - critPay a b W v i := by
  classical
  have hvi : Function.update v i (v i) = v := Function.update_eq_self i v
  unfold critPay
  simp only [Function.update_idem, Set.indicator, Set.mem_setOf_eq]
  by_cases h1 : W (Function.update v i z) i <;> by_cases h2 : W v i
  · simp [h1, h2]
  · simp only [h1, h2, if_true, if_false]
    have : v i ≤ sInf {t | t ∈ Set.Icc a b ∧ W (Function.update v i t) i} := by
      refine le_csInf ⟨z, hz, h1⟩ fun t ht => ?_
      by_contra hlt
      exact h2 (hvi ▸ hW v i t ht.1 (v i) (hv i) (not_le.1 hlt).le ht.2)
    linarith
  · simp only [h1, h2, if_true, if_false]
    have : sInf {t | t ∈ Set.Icc a b ∧ W (Function.update v i t) i} ≤ v i :=
      csInf_le (critSet_bddBelow v i) ⟨hv i, by rwa [hvi]⟩
    linarith
  · simp [h1, h2]

theorem crit_ir {v : Fin n → ℝ} (hv : v ∈ box n a b) (i : Fin n) :
    0 ≤ v i * Set.indicator {j | W v j} (fun _ => (1 : ℝ)) i - critPay a b W v i := by
  classical
  unfold critPay
  simp only [Set.indicator, Set.mem_setOf_eq]
  by_cases h2 : W v i
  · simp only [h2, if_true]
    have : sInf {t | t ∈ Set.Icc a b ∧ W (Function.update v i t) i} ≤ v i :=
      csInf_le (critSet_bddBelow v i) ⟨hv i, by rwa [Function.update_eq_self]⟩
    linarith
  · simp [h2]

theorem critPay_mem (ha : 0 ≤ a) (hab : a ≤ b) (v : Fin n → ℝ) (i : Fin n) :
    critPay a b W v i ∈ Set.Icc 0 b := by
  classical
  unfold critPay
  split_ifs with h
  · rcases Set.eq_empty_or_nonempty {t | t ∈ Set.Icc a b ∧ W (Function.update v i t) i} with e | ⟨t, ht⟩
    · rw [e, Real.sInf_empty]; exact ⟨le_rfl, ha.trans hab⟩
    · exact ⟨ha.trans (le_csInf ⟨t, ht⟩ fun _ h => h.1.1),
        (csInf_le (critSet_bddBelow v i) ht).trans ht.1.2⟩
  · exact ⟨le_rfl, ha.trans hab⟩

end

/-- The critical payment is measurable in any parameters on which the winning rule depends
measurably. -/
theorem measurable_critPay {α : Type*} [MeasurableSpace α] (hab : a ≤ b)
    {W : α → (Fin n → ℝ) → Fin n → Prop}
    (hm : ∀ i, MeasurableSet {z : α × (Fin n → ℝ) | W z.1 z.2 i})
    (hW : ∀ ω, MonoRule a b (W ω)) (i : Fin n) :
    Measurable fun z : α × (Fin n → ℝ) => critPay a b (W z.1) z.2 i := by
  classical
  unfold critPay
  refine Measurable.ite (hm i) ?_ measurable_const
  have hup : ∀ t : ℝ, MeasurableSet {z : α × (Fin n → ℝ) | W z.1 (Function.update z.2 i t) i} := by
    intro t
    have : Measurable fun z : α × (Fin n → ℝ) => (z.1, Function.update z.2 i t) := by
      refine measurable_fst.prodMk (measurable_pi_lambda _ fun j => ?_)
      by_cases h : j = i
      · subst h; simp
      · simp only [Function.update_of_ne h]; fun_prop
    exact this (hm i)
  refine measurable_of_Iio fun c => ?_
  have e : (fun z : α × (Fin n → ℝ) =>
      sInf {t | t ∈ Set.Icc a b ∧ W z.1 (Function.update z.2 i t) i}) ⁻¹' Set.Iio c =
      ({z | W z.1 (Function.update z.2 i b) i} ∩
        ({z | b < c ∧ True} ∪ ⋃ q : {q : ℚ // (q : ℝ) ∈ Set.Icc a b ∧ (q : ℝ) < c},
          {z | W z.1 (Function.update z.2 i (q.1 : ℝ)) i})) ∪
      ({z | W z.1 (Function.update z.2 i b) i}ᶜ ∩ {_z | (0 : ℝ) < c}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_iUnion, Set.mem_compl_iff, and_true]
    by_cases hb : W z.1 (Function.update z.2 i b) i
    · have hne : {t | t ∈ Set.Icc a b ∧ W z.1 (Function.update z.2 i t) i}.Nonempty :=
        ⟨b, ⟨hab, le_rfl⟩, hb⟩
      simp only [hb, true_and, not_true, false_and, or_false]
      rw [csInf_lt_iff (critSet_bddBelow (W := W z.1) z.2 i) hne]
      constructor
      · rintro ⟨t, ⟨ht, hWt⟩, htc⟩
        rcases ht.2.eq_or_lt with h | h
        · left; rwa [← h]
        · right
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min h htc)
          have hq : (q : ℝ) ∈ Set.Icc a b :=
            ⟨ht.1.trans hq1.le, (hq2.le.trans (min_le_left _ _))⟩
          exact ⟨⟨q, hq, hq2.trans_le (min_le_right _ _)⟩, hW _ _ _ t ht _ hq hq1.le hWt⟩
      · rintro (h | ⟨q, hq⟩)
        · exact ⟨b, ⟨⟨hab, le_rfl⟩, hb⟩, h⟩
        · exact ⟨q.1, ⟨q.2.1, hq⟩, q.2.2⟩
    · have hemp : {t | t ∈ Set.Icc a b ∧ W z.1 (Function.update z.2 i t) i} = ∅ := by
        ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun ht h => hb (hW _ _ _ t ht b ⟨hab, le_rfl⟩ ht.2 h)
      rw [hemp, Real.sInf_empty]; simp [hb]
  rw [e]
  refine ((hup b).inter (MeasurableSet.union (MeasurableSet.const _) ?_)).union
    ((hup b).compl.inter (MeasurableSet.const _))
  exact MeasurableSet.iUnion fun q => hup _

/-- The auction with coins `ω ~ μ`, winning rule `W ω`, and critical payments. -/
noncomputable def critMech (ha : 0 ≤ a) (hab : a ≤ b) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → (Fin n → ℝ) → Fin n → Prop)
    (hm : ∀ i, MeasurableSet {z : Ω × (Fin n → ℝ) | W z.1 z.2 i})
    (hcap : ∀ ω, ∀ v ∈ box n a b, {i | W ω v i}.ncard ≤ k)
    (hW : ∀ ω, MonoRule a b (W ω)) : CoinMechanism n k a b where
  Ω := Ω
  μ := μ
  win ω v := {i | W ω v i}
  pay ω v i := critPay a b (W ω) v i
  meas_win := hm
  meas_pay := measurable_critPay hab hm hW
  feasible := hcap
  integrable_pay v _ i := by
    refine Integrable.of_bound (((measurable_critPay hab hm hW i).comp
      (measurable_id.prodMk measurable_const : Measurable fun ω : Ω => (ω, v))).aestronglyMeasurable)
      b (Filter.Eventually.of_forall fun ω => ?_)
    have := critPay_mem (W := W ω) ha hab v i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  ic v hv i z hz := by
    have hs : ∀ v, MeasurableSet {ω | W ω v i} := fun v =>
      (measurable_id.prodMk measurable_const : Measurable fun ω : Ω => (ω, v)) (hm i)
    have hp : ∀ v, Integrable (fun ω => critPay a b (W ω) v i) μ := fun v => by
      refine Integrable.of_bound (((measurable_critPay hab hm hW i).comp
        (measurable_id.prodMk measurable_const : Measurable fun ω : Ω => (ω, v))).aestronglyMeasurable)
        b (Filter.Eventually.of_forall fun ω => ?_)
      have := critPay_mem (W := W ω) ha hab v i
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
    have e : ∀ v, μ.real {ω | W ω v i} = ∫ ω, {ω | W ω v i}.indicator (fun _ => (1 : ℝ)) ω ∂μ :=
      fun v => by rw [integral_indicator_const _ (hs v), smul_eq_mul, mul_one]
    have hii : ∀ v, Integrable ({ω | W ω v i}.indicator (fun _ => (1 : ℝ))) μ := fun v =>
      (integrable_const _).indicator (hs v)
    simp only [Set.mem_setOf_eq]
    rw [e, e, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hii _).const_mul _) (hp _), ← integral_sub ((hii _).const_mul _) (hp _)]
    refine integral_mono (((hii _).const_mul _).sub (hp _)) (((hii _).const_mul _).sub (hp _))
      fun ω => ?_
    exact crit_ic (hW ω) hv i hz
  ir v hv i := by
    have hs : MeasurableSet {ω | W ω v i} :=
      (measurable_id.prodMk measurable_const : Measurable fun ω : Ω => (ω, v)) (hm i)
    have hp : Integrable (fun ω => critPay a b (W ω) v i) μ := by
      refine Integrable.of_bound (((measurable_critPay hab hm hW i).comp
        (measurable_id.prodMk measurable_const : Measurable fun ω : Ω => (ω, v))).aestronglyMeasurable)
        b (Filter.Eventually.of_forall fun ω => ?_)
      have := critPay_mem (W := W ω) ha hab v i
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
    have e : μ.real {ω | W ω v i} = ∫ ω, {ω | W ω v i}.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_one]
    simp only [Set.mem_setOf_eq]
    rw [e, ← integral_const_mul,
      ← integral_sub (((integrable_const _).indicator hs).const_mul _) hp]
    exact integral_nonneg fun ω => crit_ir hv i

/-- The auction is truthful and individually rational at every realization of its coins. -/
def CoinMechanism.ExPostTruthful (M : CoinMechanism n k a b) : Prop :=
  ∀ ω, ∀ v ∈ box n a b, ∀ i,
    (∀ z ∈ Set.Icc a b,
      v i * Set.indicator (M.win ω (Function.update v i z)) (fun _ => (1 : ℝ)) i
        - M.pay ω (Function.update v i z) i
        ≤ v i * Set.indicator (M.win ω v) (fun _ => (1 : ℝ)) i - M.pay ω v i) ∧
    0 ≤ v i * Set.indicator (M.win ω v) (fun _ => (1 : ℝ)) i - M.pay ω v i

theorem critMech_exPostTruthful (ha : 0 ≤ a) (hab : a ≤ b) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → (Fin n → ℝ) → Fin n → Prop)
    (hm : ∀ i, MeasurableSet {z : Ω × (Fin n → ℝ) | W z.1 z.2 i})
    (hcap : ∀ ω, ∀ v ∈ box n a b, {i | W ω v i}.ncard ≤ k)
    (hW : ∀ ω, MonoRule a b (W ω)) :
    (critMech (k := k) ha hab μ W hm hcap hW).ExPostTruthful :=
  fun ω _ hv i => ⟨fun _ hz => crit_ic (hW ω) hv i hz, crit_ir hv i⟩

end RMUA
