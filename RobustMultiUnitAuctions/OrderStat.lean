import Mathlib

/-!
# Order statistics and the first-best surplus

`ordStat v j` is `v^{(j)}`, the `j`th highest entry (1-indexed), with `v^{(j)} = 0` for `j > n`.
-/

namespace RMUA
open Finset MeasureTheory Set
open scoped Classical in
/-- Number of coordinates of `v` in `S`. -/
noncomputable def cnt {n : ℕ} (S : Set ℝ) (v : Fin n → ℝ) : ℕ := #{i | v i ∈ S}

/-- `v^{(j)}`: the `j`th highest coordinate; zero outside `1 ≤ j ≤ n` (as in `v^{(n+1)}=0`). -/
noncomputable def ordStat {n : ℕ} (v : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ n then v (Tuple.sort v ⟨n - j, by omega⟩) else 0

/-- The sum of the `k` highest coordinates. -/
noncomputable def topSum {n : ℕ} (k : ℕ) (v : Fin n → ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 k, ordStat v j

variable {n : ℕ}

theorem cnt_le (S : Set ℝ) (v : Fin n → ℝ) : cnt S v ≤ n := by
  classical
  unfold cnt; exact (card_filter_le _ _).trans (by simp)

theorem cnt_mono {S T : Set ℝ} (h : S ⊆ T) (v : Fin n → ℝ) : cnt S v ≤ cnt T v := by
  classical
  unfold cnt
  exact card_le_card fun i hi => by simp at hi ⊢; exact h hi

theorem ordStat_mem_iff {S : Set ℝ} (hS : IsUpperSet S) (v : Fin n → ℝ) {j : ℕ} (h1 : 1 ≤ j)
    (hj : j ≤ n) : ordStat v j ∈ S ↔ j ≤ cnt S v := by
  classical
  have hmono : Monotone (v ∘ Tuple.sort v) := Tuple.monotone_sort v
  have hc : cnt S v = #{i | (v ∘ Tuple.sort v) i ∈ S} := by
    unfold cnt
    refine (card_bij (fun i _ => Tuple.sort v i) ?_ ?_ ?_).symm
    · intro i hi; simpa using hi
    · intro i _ j _ hij; exact (Tuple.sort v).injective hij
    · intro b hb; exact ⟨(Tuple.sort v).symm b, by simpa using hb, by simp⟩
  have he : ordStat v j = (v ∘ Tuple.sort v) ⟨n - j, by omega⟩ := by
    unfold ordStat; rw [dif_pos ⟨h1, hj⟩]; rfl
  rw [hc, he]
  constructor
  · intro h
    have : Finset.Ici (⟨n - j, by omega⟩ : Fin n) ⊆
        ({i | (v ∘ Tuple.sort v) i ∈ S} : Finset (Fin n)) := by
      intro i hi
      simp only [Finset.mem_Ici] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hS (hmono hi) h
    have h2 := Finset.card_le_card this
    rw [Fin.card_Ici] at h2
    simp only at h2; omega
  · intro h
    by_contra hcon
    have : ({i | (v ∘ Tuple.sort v) i ∈ S} : Finset (Fin n)) ⊆ Finset.Ioi ⟨n - j, by omega⟩ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_Ioi]
      by_contra hlt
      exact hcon (hS (hmono (not_lt.1 hlt)) hi)
    have h2 := Finset.card_le_card this
    rw [Fin.card_Ioi] at h2
    simp only at h2; omega

theorem lt_ordStat_iff (v : Fin n → ℝ) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) (t : ℝ) :
    t < ordStat v j ↔ j ≤ cnt (Ioi t) v := ordStat_mem_iff (isUpperSet_Ioi t) v h1 hj

theorem le_ordStat_iff (v : Fin n → ℝ) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) (t : ℝ) :
    t ≤ ordStat v j ↔ j ≤ cnt (Ici t) v := ordStat_mem_iff (isUpperSet_Ici t) v h1 hj

theorem ordStat_of_gt (v : Fin n → ℝ) {j : ℕ} (hj : n < j) : ordStat v j = 0 := by
  unfold ordStat; rw [dif_neg (by omega)]

theorem ordStat_mem (v : Fin n → ℝ) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) :
    ∃ i, ordStat v j = v i := by
  unfold ordStat; rw [dif_pos ⟨h1, hj⟩]; exact ⟨_, rfl⟩

theorem ordStat_mem_Icc {a b : ℝ} {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Icc a b) {j : ℕ} (h1 : 1 ≤ j)
    (hj : j ≤ n) : ordStat v j ∈ Icc a b := by
  obtain ⟨i, hi⟩ := ordStat_mem v h1 hj; rw [hi]; exact hv i

/-- The order statistics are nonincreasing. -/
theorem ordStat_anti (v : Fin n → ℝ) {i j : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    ordStat v j ≤ ordStat v i :=
  (le_ordStat_iff v h1 (hij.trans hj) _).2
    (hij.trans ((le_ordStat_iff v (h1.trans hij) hj _).1 le_rfl))

theorem cnt_eq_sum (S : Set ℝ) (v : Fin n → ℝ) :
    (cnt S v : ℝ) = ∑ i, S.indicator (fun _ => (1 : ℝ)) (v i) := by
  classical
  unfold cnt
  rw [card_filter]; push_cast
  exact sum_congr rfl fun i _ => by simp [Set.indicator]

theorem measurable_cnt {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (cnt S : (Fin n → ℝ) → ℕ) := by
  classical
  have : (cnt S : (Fin n → ℝ) → ℕ) = fun v => ∑ i, if v i ∈ S then 1 else 0 := by
    ext v; unfold cnt; rw [card_filter]
  rw [this]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurable_pi_apply i hS) measurable_const measurable_const

/-- Joint measurability of the strict counts in level and profile. -/
theorem measurable_cnt_Ioi : Measurable fun z : ℝ × (Fin n → ℝ) => cnt (Ioi z.1) z.2 := by
  classical
  have : (fun z : ℝ × (Fin n → ℝ) => cnt (Ioi z.1) z.2) =
      fun z => ∑ i, if z.1 < z.2 i then 1 else 0 := by
    ext v; unfold cnt; rw [card_filter]; rfl
  rw [this]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_lt measurable_fst (by fun_prop)) measurable_const
    measurable_const

theorem measurable_cnt_Ici : Measurable fun z : ℝ × (Fin n → ℝ) => cnt (Ici z.1) z.2 := by
  classical
  have : (fun z : ℝ × (Fin n → ℝ) => cnt (Ici z.1) z.2) =
      fun z => ∑ i, if z.1 ≤ z.2 i then 1 else 0 := by
    ext v; unfold cnt; rw [card_filter]; rfl
  rw [this]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) measurable_const
    measurable_const

theorem measurable_ordStat (j : ℕ) : Measurable fun v : Fin n → ℝ => ordStat v j := by
  by_cases hj : 1 ≤ j ∧ j ≤ n
  · refine measurable_of_Ioi fun t => ?_
    have : (fun v : Fin n → ℝ => ordStat v j) ⁻¹' Ioi t = cnt (Ioi t) ⁻¹' (Ici j) := by
      ext v; exact lt_ordStat_iff v hj.1 hj.2 t
    rw [this]
    exact measurable_cnt measurableSet_Ioi (measurableSet_Ici)
  · have : (fun v : Fin n → ℝ => ordStat v j) = fun _ => 0 := by
      ext v; unfold ordStat; rw [dif_neg hj]
    rw [this]; exact measurable_const

theorem measurable_topSum (k : ℕ) : Measurable fun v : Fin n → ℝ => topSum k v :=
  Finset.measurable_sum _ fun j _ => measurable_ordStat j

/-- Layer-cake for one number: `(y-s)_+ = ∫_s^b 1{t<y}`. -/
theorem integral_indicator_lt {s b y : ℝ} (hs : s ≤ b) (hy : y ≤ b) :
    ∫ t in s..b, (if t < y then (1 : ℝ) else 0) = max (y - s) 0 := by
  rcases le_total y s with h | h
  · rw [max_eq_right (by linarith), intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht; rw [uIcc_of_le hs] at ht; simp; linarith [ht.1]
  · rw [max_eq_left (by linarith)]
    rw [intervalIntegral.integral_of_le hs,
      show (fun t => if t < y then (1 : ℝ) else 0) = (Iio y).indicator (fun _ => 1) by
        ext t; simp [Set.indicator]]
    rw [setIntegral_indicator measurableSet_Iio]
    rcases hy.eq_or_lt with rfl | hy
    · have : Ioc s y ∩ Iio y = Ioo s y := by ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]; grind
      rw [this]; simp [h]
    · have : Ioc s b ∩ Iio y = Ioo s y := by ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]; grind
      rw [this]; simp [h]

theorem intervalIntegrable_ite_lt (s b y : ℝ) :
    IntervalIntegrable (fun t => if t < y then (1 : ℝ) else 0) volume s b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ ?_
  · exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by simp only; split_ifs <;> simp

/-- `∑_{j≤k} 1{v^{(j)}>t} = min(#{v_i>t},k)`. -/
theorem sum_ite_lt_ordStat (v : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) (t : ℝ) :
    ∑ j ∈ Finset.Icc 1 k, (if t < ordStat v j then (1 : ℝ) else 0) =
      ((min (cnt (Ioi t) v) k : ℕ) : ℝ) := by
  have : ∀ j ∈ Finset.Icc 1 k, (if t < ordStat v j then (1 : ℝ) else 0) =
      if j ≤ cnt (Ioi t) v then 1 else 0 := by
    intro j hj; rw [Finset.mem_Icc] at hj
    simp only [lt_ordStat_iff v hj.1 (hj.2.trans hk) t]
  rw [sum_congr rfl this, ← sum_filter]
  have h2 : (Finset.Icc 1 k).filter (fun j => j ≤ cnt (Ioi t) v) =
      Finset.Icc 1 (min (cnt (Ioi t) v) k) := by ext j; simp; omega
  rw [h2]; simp

/-- Pointwise version of (7). -/
theorem topSum_eq {a b : ℝ} (hab : a ≤ b) {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Icc a b) {k : ℕ}
    (hk : k ≤ n) : topSum k v = k * a + ∫ t in a..b, ((min (cnt (Ioi t) v) k : ℕ) : ℝ) := by
  have h1 : ∀ j ∈ Finset.Icc 1 k, ordStat v j =
      a + ∫ t in a..b, (if t < ordStat v j then (1 : ℝ) else 0) := by
    intro j hj; rw [Finset.mem_Icc] at hj
    have := ordStat_mem_Icc hv hj.1 (hj.2.trans hk)
    rw [integral_indicator_lt hab this.2, max_eq_left (by linarith [this.1])]; ring
  unfold topSum
  rw [sum_congr rfl h1, sum_add_distrib, ← intervalIntegral.integral_finset_sum
    (fun j _ => intervalIntegrable_ite_lt _ _ _)]
  simp only [sum_ite_lt_ordStat v hk]
  simp

theorem intervalIntegrable_cnt (v : Fin n → ℝ) (g : ℕ → ℝ) (s b : ℝ) :
    IntervalIntegrable (fun t => g (cnt (Ioi t) v)) volume s b := by
  have hm : Measurable fun t : ℝ => g (cnt (Ioi t) v) :=
    (measurable_from_nat (f := g)).comp
      (measurable_cnt_Ioi.comp (measurable_id.prodMk measurable_const))
  refine (intervalIntegrable_const (c := ∑ j ∈ range (n + 1), |g j|)).mono_fun
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  refine le_trans ?_ (le_abs_self _)
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _)
    (by simp [cnt_le])

/-- Any feasible allocation has surplus at most the first best, at every profile. -/
theorem sum_mul_le_topSum {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {v : Fin n → ℝ}
    (hv : ∀ i, v i ∈ Icc a b) {k : ℕ} (hk : k ≤ n) {x : Fin n → ℝ} (h0 : ∀ i, 0 ≤ x i)
    (h1 : ∀ i, x i ≤ 1) (hs : ∑ i, x i ≤ k) : ∑ i, v i * x i ≤ topSum k v := by
  have e : ∀ i, v i * x i = a * x i + ∫ t in a..b, (if t < v i then (1 : ℝ) else 0) * x i := by
    intro i
    rw [intervalIntegral.integral_mul_const, integral_indicator_lt hab (hv i).2,
      max_eq_left (by linarith [(hv i).1])]; ring
  rw [topSum_eq hab hv hk, sum_congr rfl fun i _ => e i, sum_add_distrib, ← mul_sum,
    ← intervalIntegral.integral_finset_sum
      (fun i _ => (intervalIntegrable_ite_lt _ _ _).mul_const _)]
  refine add_le_add (by nlinarith) (intervalIntegral.integral_mono_on hab ?_
    (intervalIntegrable_cnt v (fun j => ((min j k : ℕ) : ℝ)) a b) fun t _ => ?_)
  · have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (Finset.univ)
      (f := fun i t => (if t < v i then (1 : ℝ) else 0) * x i)
      (fun i _ => (intervalIntegrable_ite_lt _ _ _).mul_const _)
    simpa [Finset.sum_fn] using this
  · push_cast
    refine le_min ?_ ?_
    · rw [cnt_eq_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases h : t < v i
      · simp [Set.indicator, h, h1 i]
      · simp [Set.indicator, h]
    · refine le_trans (sum_le_sum fun i _ => ?_) hs
      split_ifs <;> simp [h0 i]

theorem topSum_mem_Icc {a b : ℝ} {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Icc a b) {k : ℕ} (hk : k ≤ n) :
    topSum k v ∈ Icc (k * a) (k * b) := by
  unfold topSum
  constructor
  · calc (k : ℝ) * a = ∑ _j ∈ Finset.Icc 1 k, a := by simp
      _ ≤ _ := sum_le_sum fun j hj => by
        rw [Finset.mem_Icc] at hj; exact (ordStat_mem_Icc hv hj.1 (hj.2.trans hk)).1
  · calc _ ≤ ∑ _j ∈ Finset.Icc 1 k, b := sum_le_sum fun j hj => by
          rw [Finset.mem_Icc] at hj; exact (ordStat_mem_Icc hv hj.1 (hj.2.trans hk)).2
      _ = _ := by simp

end RMUA
