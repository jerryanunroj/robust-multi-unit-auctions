import RobustMultiUnitAuctions.DemandCutoffs
import RobustMultiUnitAuctions.Theorem1

/-!
# The model when each buyer wants up to `d` units (Section 3.3, Proposition 2, and Appendix A.3)

* `UnitMechanism n k d a b` : expected quantities in `[0,d]` that sum to at most `k`, DSIC and ex post IR.
* `UnitCoinMechanism n k d a b` : a mechanism with explicit coins. Every realized quantity is a whole
  number of at most `d` units, and they sum to at most `k`.
* `unitSum k d v` : the benchmark at a profile, the value of the `k` units if the buyers are served from
  the highest value down with `d` units each.
* `unitAuction` : a lottery over the two formats, in units.
-/

namespace RMUA.Dem
open Finset MeasureTheory Set

variable {n k d : ℕ} {a b : ℝ}

/-- A direct mechanism in expectation over its coins when each buyer values up to `d` units equally. -/
structure UnitMechanism (n k d : ℕ) (a b : ℝ) where
  /-- expected number of units of buyer `i` -/
  x : (Fin n → ℝ) → Fin n → ℝ
  /-- expected payment of buyer `i` -/
  p : (Fin n → ℝ) → Fin n → ℝ
  meas_x : ∀ i, Measurable fun v => x v i
  meas_p : ∀ i, Measurable fun v => p v i
  x_nonneg : ∀ v ∈ box n a b, ∀ i, 0 ≤ x v i
  x_le : ∀ v ∈ box n a b, ∀ i, x v i ≤ d
  feasible : ∀ v ∈ box n a b, ∑ i, x v i ≤ k
  ic : ∀ v ∈ box n a b, ∀ i, ∀ z ∈ Set.Icc a b,
    v i * x (Function.update v i z) i - p (Function.update v i z) i ≤ v i * x v i - p v i
  ir : ∀ v ∈ box n a b, ∀ i, 0 ≤ v i * x v i - p v i

/-- A mechanism with explicit coins that allocates whole units. -/
structure UnitCoinMechanism (n k d : ℕ) (a b : ℝ) where
  /-- the coins -/
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  /-- the law of the coins -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- realized quantities -/
  qty : Ω → (Fin n → ℝ) → Fin n → ℕ
  /-- realized payments -/
  pay : Ω → (Fin n → ℝ) → Fin n → ℝ
  meas_qty : ∀ i, Measurable fun z : Ω × (Fin n → ℝ) => qty z.1 z.2 i
  meas_pay : ∀ i, Measurable fun z : Ω × (Fin n → ℝ) => pay z.1 z.2 i
  qty_le : ∀ ω, ∀ v ∈ box n a b, ∀ i, qty ω v i ≤ d
  feasible : ∀ ω, ∀ v ∈ box n a b, ∑ i, qty ω v i ≤ k
  integrable_pay : ∀ v ∈ box n a b, ∀ i, Integrable (fun ω => pay ω v i) μ
  ic : ∀ v ∈ box n a b, ∀ i, ∀ z ∈ Set.Icc a b,
    v i * (∫ ω, (qty ω (Function.update v i z) i : ℝ) ∂μ) - ∫ ω, pay ω (Function.update v i z) i ∂μ
      ≤ v i * (∫ ω, (qty ω v i : ℝ) ∂μ) - ∫ ω, pay ω v i ∂μ
  ir : ∀ v ∈ box n a b, ∀ i, 0 ≤ v i * (∫ ω, (qty ω v i : ℝ) ∂μ) - ∫ ω, pay ω v i ∂μ

attribute [instance] UnitCoinMechanism.mΩ UnitCoinMechanism.prob

theorem UnitCoinMechanism.integrable_qty (M : UnitCoinMechanism n k d a b) {v : Fin n → ℝ}
    (hv : v ∈ box n a b) (i : Fin n) : Integrable (fun ω => (M.qty ω v i : ℝ)) M.μ := by
  refine Integrable.of_bound (C := (d : ℝ)) ((measurable_from_nat (f := fun j : ℕ => (j : ℝ))).comp
    ((M.meas_qty i).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast M.qty_le ω v hv i

/-- The expected quantities and payments of a mechanism with coins. -/
noncomputable def UnitCoinMechanism.toUnit (M : UnitCoinMechanism n k d a b) :
    UnitMechanism n k d a b where
  x v i := ∫ ω, (M.qty ω v i : ℝ) ∂M.μ
  p v i := ∫ ω, M.pay ω v i ∂M.μ
  meas_x i := (((measurable_from_nat (f := fun j : ℕ => (j : ℝ))).comp
    (M.meas_qty i)).stronglyMeasurable.integral_prod_left').measurable
  meas_p i := ((M.meas_pay i).stronglyMeasurable.integral_prod_left').measurable
  x_nonneg _ _ _ := integral_nonneg fun _ => Nat.cast_nonneg _
  x_le v hv i := by
    calc _ ≤ ∫ _ω, (d : ℝ) ∂M.μ := integral_mono (M.integrable_qty hv i) (integrable_const _)
          fun ω => by beta_reduce; exact_mod_cast M.qty_le ω v hv i
      _ = d := by simp
  feasible v hv := by
    rw [← integral_finset_sum _ fun i _ => M.integrable_qty hv i]
    calc _ ≤ ∫ _ω, (k : ℝ) ∂M.μ := integral_mono
          (integrable_finset_sum _ fun i _ => M.integrable_qty hv i) (integrable_const _)
          fun ω => by beta_reduce; exact_mod_cast M.feasible ω v hv
      _ = k := by simp
  ic := M.ic
  ir := M.ir

/-- Truth-telling is optimal and gives a nonnegative utility for every realization of the coins. -/
def UnitCoinMechanism.ExPostTruthful (M : UnitCoinMechanism n k d a b) : Prop :=
  ∀ ω, ∀ v ∈ box n a b, ∀ i,
    (∀ z ∈ Set.Icc a b,
      v i * M.qty ω (Function.update v i z) i - M.pay ω (Function.update v i z) i
        ≤ v i * M.qty ω v i - M.pay ω v i) ∧
    0 ≤ v i * M.qty ω v i - M.pay ω v i

/-- The highest possible value of `k` units when each buyer uses at most `d`: units `0,…,d-1` go to the
buyer with the highest value, units `d,…,2d-1` to the next, and so on. -/
noncomputable def unitSum (k d : ℕ) (v : Fin n → ℝ) : ℝ := ∑ r ∈ range k, ordStat v (r / d + 1)

/-- The benchmark. -/
noncomputable def benchU (n k d : ℕ) (F : Measure ℝ) : ℝ := ∫ v, unitSum k d v ∂(iid n F)

noncomputable def RevU (M : UnitMechanism n k d a b) (F : Measure ℝ) : EReal :=
  eexp (iid n F) fun v => ∑ i, M.p v i

/-- The `λ`-regret. -/
noncomputable def lossU (lam : ℝ) (M : UnitMechanism n k d a b) (F : Measure ℝ) : EReal :=
  ((lam * benchU n k d F : ℝ) : EReal) - RevU M F

noncomputable def worstLossU (lam : ℝ) (M : UnitMechanism n k d a b) : EReal :=
  ⨆ F ∈ Laws a b, lossU lam M F

/-- The minimax value over all mechanisms. -/
noncomputable def valueU (n k d : ℕ) (a b lam : ℝ) : EReal :=
  ⨅ M : UnitMechanism n k d a b, worstLossU lam M

def IsOptimalU (lam : ℝ) (M : UnitMechanism n k d a b) : Prop := worstLossU lam M = valueU n k d a b lam

/-! ### The benchmark as an average -/

/-- The supply per unit of demand, `k/d = ⌊k/d⌋ + θ`. -/
noncomputable def par (n k d : ℕ) (hd : 1 ≤ d) (hdk : d ≤ k) (hk : k < n * d) : Par where
  n := n
  m := k / d
  θ := ((k % d : ℕ) : ℝ) / d
  hm := (Nat.one_le_div_iff hd).2 hdk
  hmn := (Nat.div_lt_iff_lt_mul hd).2 hk
  h0 := by positivity
  h1 := by
    rw [div_lt_one (by exact_mod_cast hd)]; exact_mod_cast Nat.mod_lt k hd

theorem unitSum_eq (hd : 1 ≤ d) (v : Fin n → ℝ) :
    unitSum k d v = (d - (k % d : ℕ)) * topSum (k / d) v + (k % d : ℕ) * topSum (k / d + 1) v := by
  have key : ∀ m r, r ≤ d → ∑ j ∈ range (d * m + r), ordStat v (j / d + 1) =
      d * topSum m v + r * ordStat v (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro r hr
      rw [mul_zero, zero_add]
      rw [Finset.sum_congr rfl (g := fun _ => ordStat v (0 + 1)) fun j hj => by
        rw [Nat.div_eq_of_lt ((Finset.mem_range.1 hj).trans_le hr)]]
      simp [topSum]
    | succ m ih =>
      intro r hr
      rw [Finset.sum_range_add, show d * (m + 1) = d * m + d by ring, ih d le_rfl]
      rw [Finset.sum_congr rfl (g := fun _ => ordStat v (m + 1 + 1)) fun j hj => by
        rw [show d * m + d + j = d * (m + 1) + j by ring, Nat.mul_add_div (by omega)]
        rcases Nat.lt_or_ge j d with h | h
        · rw [Nat.div_eq_of_lt h, add_zero]
        · exact absurd ((Finset.mem_range.1 hj).trans_le hr) (not_lt.2 h)]
      have : topSum (m + 1) v = topSum m v + ordStat v (m + 1) := by
        unfold topSum; rw [Finset.sum_Icc_succ_top (by omega)]
      rw [this]; simp; ring
  have h1 := key (k / d) (k % d) (Nat.mod_lt k hd).le
  rw [Nat.div_add_mod] at h1
  have : topSum (k / d + 1) v = topSum (k / d) v + ordStat v (k / d + 1) := by
    unfold topSum; rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 _)]
  unfold unitSum; rw [h1, this]; ring

/-- No allocation of `k` units with at most `d` per buyer is worth more than the benchmark. -/
theorem sum_mul_le_unitSum (hd : 1 ≤ d) (hk : k < n * d) (ha : 0 ≤ a) (hab : a ≤ b) {v : Fin n → ℝ}
    (hv : v ∈ box n a b) {x : Fin n → ℝ} (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ d)
    (hs : ∑ i, x i ≤ k) : ∑ i, v i * x i ≤ unitSum k d v := by
  have hmn : k / d < n := (Nat.div_lt_iff_lt_mul hd).2 hk
  have hr : ((k % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt k hd).le
  have hkw : (d : ℝ) * (k / d : ℕ) + (k % d : ℕ) = k := by exact_mod_cast Nat.div_add_mod k d
  have e : ∀ i, v i * x i = a * x i + ∫ t in a..b, (if t < v i then (1 : ℝ) else 0) * x i := by
    intro i
    rw [intervalIntegral.integral_mul_const, integral_indicator_lt hab (hv i).2,
      max_eq_left (by linarith [(hv i).1])]; ring
  have i1 := intervalIntegrable_cnt v (fun j => ((min j (k / d) : ℕ) : ℝ)) a b
  have i2 := intervalIntegrable_cnt v (fun j => ((min j (k / d + 1) : ℕ) : ℝ)) a b
  have e2 : unitSum k d v = a * k + ∫ t in a..b,
      ((d - (k % d : ℕ)) * ((min (cnt (Ioi t) v) (k / d) : ℕ) : ℝ) +
        (k % d : ℕ) * ((min (cnt (Ioi t) v) (k / d + 1) : ℕ) : ℝ)) := by
    rw [unitSum_eq hd, topSum_eq hab hv hmn.le, topSum_eq hab hv (Nat.succ_le_of_lt hmn),
      intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hkw]
    push_cast; ring
  rw [e2, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← intervalIntegral.integral_finset_sum
      (fun i _ => (intervalIntegrable_ite_lt _ _ _).mul_const _)]
  refine add_le_add (mul_le_mul_of_nonneg_left hs ha) (intervalIntegral.integral_mono_on hab ?_
    ((i1.const_mul _).add (i2.const_mul _)) fun t _ => ?_)
  · have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (Finset.univ)
      (f := fun i t => (if t < v i then (1 : ℝ) else 0) * x i)
      (fun i _ => (intervalIntegrable_ite_lt _ _ _).mul_const _)
    simpa [Finset.sum_fn] using this
  · have g1 : ∑ i, (if t < v i then (1 : ℝ) else 0) * x i ≤ d * cnt (Ioi t) v := by
      rw [cnt_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : t < v i
      · simp [Set.indicator, h, h1 i]
      · simp [Set.indicator, h]
    have g2 : ∑ i, (if t < v i then (1 : ℝ) else 0) * x i ≤ k := by
      refine (Finset.sum_le_sum fun i _ => ?_).trans hs
      split_ifs <;> simp [h0 i]
    rcases Nat.lt_or_ge (k / d) (cnt (Ioi t) v) with h | h
    · refine g2.trans (le_of_eq ?_)
      rw [min_eq_right h.le, min_eq_right h, ← hkw]; push_cast; ring
    · refine g1.trans (le_of_eq ?_)
      rw [min_eq_left h, min_eq_left (h.trans (Nat.le_succ _))]; ring

section model
variable (hd : 1 ≤ d) (hdk : d ≤ k) (hk : k < n * d)

theorem d_mul_θ : (d : ℝ) * (par n k d hd hdk hk).θ = (k % d : ℕ) := by
  have : (d : ℝ) ≠ 0 := by positivity
  simp only [par]; field_simp

theorem d_mul_κ : (d : ℝ) * (par n k d hd hdk hk).κ = k := by
  unfold Par.κ; rw [mul_add, d_mul_θ]
  simp only [par]; exact_mod_cast Nat.div_add_mod k d

theorem d_mul_avg (f : ℕ → ℝ) : (d : ℝ) * avg (par n k d hd hdk hk) f =
    (d - (k % d : ℕ)) * f (k / d) + (k % d : ℕ) * f (k / d + 1) := by
  rw [← d_mul_θ hd hdk hk]; unfold avg; simp only [par]; ring

theorem benchU_eq {F : Measure ℝ} (hF : IsLaw a b F) :
    benchU n k d F = d * avg (par n k d hd hdk hk) fun j => Bench n j F := by
  have hmn := (par n k d hd hdk hk).hmn
  simp only [par] at hmn
  rw [d_mul_avg]; unfold benchU Bench
  simp_rw [unitSum_eq hd]
  rw [integral_add ((integrable_topSum hF hmn.le).const_mul _) ((integrable_topSum hF hmn).const_mul _),
    integral_const_mul, integral_const_mul]

/-! ### The lower bound -/

/-- The mechanism per unit of demand, as a mechanism that may serve all buyers. -/
noncomputable def UnitMechanism.scaled (hd : 1 ≤ d) (M : UnitMechanism n k d a b) :
    Mechanism n n a b where
  x v i := M.x v i / d
  p v i := M.p v i / d
  meas_x i := (M.meas_x i).div_const _
  meas_p i := (M.meas_p i).div_const _
  x_nonneg v hv i := div_nonneg (M.x_nonneg v hv i) (Nat.cast_nonneg _)
  x_le_one v hv i := div_le_one_of_le₀ (M.x_le v hv i) (Nat.cast_nonneg _)
  feasible v hv := by
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          div_le_one_of_le₀ (M.x_le v hv i) (Nat.cast_nonneg _)
      _ = n := by simp
  ic v hv i z hz := by
    have h0 : (0 : ℝ) < d := by exact_mod_cast hd
    have := div_le_div_of_nonneg_right (M.ic v hv i z hz) h0.le
    calc _ = (v i * M.x (Function.update v i z) i - M.p (Function.update v i z) i) / d := by ring
      _ ≤ _ := this
      _ = _ := by ring
  ir v hv i := by
    have := div_nonneg (M.ir v hv i) (Nat.cast_nonneg (α := ℝ) d)
    calc 0 ≤ _ := this
      _ = _ := by ring

theorem RevU_le (M : UnitMechanism n k d a b) (hab : a ≤ b) (ha : 0 ≤ a) {F : Measure ℝ}
    (hF : IsLaw a b F) : RevU M F ≤ ((d * (M.scaled hd).revR hab F : ℝ) : EReal) := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : Integrable (fun v => (d : ℝ) * ∑ i, ((M.scaled hd).normalize hab).p v i) (iid n F) :=
    (integrable_finset_sum _ fun i _ => (M.scaled hd).integrable_normalize_p hab ha hF i).const_mul _
  unfold Mechanism.revR
  rw [← integral_const_mul, ← eexp_of_integrable hi]
  refine eexp_mono_ae (hF.ae_box.mono fun v hv => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left ((M.scaled hd).p_le_normalize hab hv i) h0.le
  calc _ = (d : ℝ) * (M.scaled hd).p v i := by simp only [UnitMechanism.scaled]; field_simp
    _ ≤ _ := this

theorem scaled_sum_le (M : UnitMechanism n k d a b) {v : Fin n → ℝ} (hv : v ∈ box n a b) :
    ∑ i, (M.scaled hd).x v i ≤ (par n k d hd hdk hk).κ := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [UnitMechanism.scaled]
  rw [← Finset.sum_div, div_le_iff₀ h0, mul_comm, d_mul_κ]
  exact M.feasible v hv

theorem scaled_sales_le (M : UnitMechanism n k d a b) {F : Measure ℝ} (hF : IsLaw a b F) :
    (M.scaled hd).sales F ≤ (par n k d hd hdk hk).κ := by
  haveI := hF.prob
  have : ∫ v, ∑ i, (M.scaled hd).x v i ∂(iid n F) ≤ ∫ _v, (par n k d hd hdk hk).κ ∂(iid n F) :=
    integral_mono_ae (integrable_finset_sum _ fun i _ => (M.scaled hd).integrable_x hF i)
      (integrable_const _) (hF.ae_box.mono fun v hv => scaled_sum_le hd hdk hk M hv)
  simpa [Mechanism.sales] using this

/-- Sales to buyers with value one: they receive at most `min{Y,κ}` in total. -/
theorem scaled_salesOne_le (M : UnitMechanism n k d a b) {F : Measure ℝ} (hF : IsLaw a b F) :
    (M.scaled hd).salesOne F ≤ A (par n k d hd hdk hk) (F.real {1}) := by
  haveI := hF.prob
  set P := par n k d hd hdk hk with hP
  have hm1 : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  have e : A P (F.real {1}) = ∫ v, avg P (fun j => ((min (cnt {1} v) j : ℕ) : ℝ)) ∂(iid n F) := by
    unfold A avg RMUA.A
    rw [integral_add ((integrable_comp_cnt F hm1 fun j => ((min j P.m : ℕ) : ℝ)).const_mul _)
      ((integrable_comp_cnt F hm1 fun j => ((min j (P.m + 1) : ℕ) : ℝ)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_cnt F hm1 fun j => ((min j P.m : ℕ) : ℝ),
      integral_cnt F hm1 fun j => ((min j (P.m + 1) : ℕ) : ℝ)]
    rfl
  rw [e]
  unfold Mechanism.salesOne
  refine integral_mono_ae (integrable_finset_sum _ fun i _ => (M.scaled hd).integrable_ind_x hF i)
    (((integrable_comp_cnt F hm1 fun j => ((min j P.m : ℕ) : ℝ)).const_mul _).add
      ((integrable_comp_cnt F hm1 fun j => ((min j (P.m + 1) : ℕ) : ℝ)).const_mul _))
    (hF.ae_box.mono fun v hv => ?_)
  beta_reduce
  have h1 : ∑ i, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (v i) * (M.scaled hd).x v i ≤
      (cnt {1} v : ℝ) := by
    rw [cnt_eq_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right ?_ ((M.scaled hd).x_le_one v hv i)
    by_cases h : v i = 1 <;> simp [Set.indicator, h]
  have h2 : ∑ i, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (v i) * (M.scaled hd).x v i ≤ P.κ := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (scaled_sum_le hd hdk hk M hv)
    refine mul_le_of_le_one_left ((M.scaled hd).x_nonneg v hv i) ?_
    by_cases h : v i = 1 <;> simp [Set.indicator, h]
  rcases Nat.lt_or_ge P.m (cnt {1} v) with h | h
  · refine h2.trans (le_of_eq ?_)
    simp only [avg]; rw [min_eq_right h.le, min_eq_right h]; unfold Par.κ; push_cast; ring
  · refine h1.trans (le_of_eq ?_)
    simp only [avg]; rw [min_eq_left h, min_eq_left (h.trans (Nat.le_succ _))]; ring

variable {a x c : ℝ}

/-- The lower bound `Ψ` for every mechanism, in units. -/
theorem psi_le_lossU (M : UnitMechanism n k d a 1) (ha0 : 0 ≤ a) (hx : 0 < x) (hx1 : x ≤ 1)
    (hc0 : 0 ≤ c) (hc : c < 1) (ha : a ≤ erU x c) (lam : ℝ) :
    ((d * psi (par n k d hd hdk hk) lam x c : ℝ) : EReal) ≤ lossU lam M (erLaw x c) := by
  have ha1 : a ≤ 1 := ha.trans (erU_le_one hx1 hc)
  have hF := isLaw_erLaw hx hx1 hc ha
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  set P := par n k d hd hdk hk with hP
  have hmn : k / d < n := P.hmn
  unfold lossU
  refine le_trans ?_ (EReal.sub_le_sub le_rfl (RevU_le hd M ha1 ha0 hF))
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  have h1 := (M.scaled hd).revR_erLaw ha0 hx hx1 hc ha ha1
  have h2 := scaled_salesOne_le hd hdk hk M hF
  rw [erLaw_atom hx hx1 hc] at h2
  have h3 : 0 ≤ ∑ i, ∫ v, (∫ t in a..(erU x c), (M.scaled hd).xi v i t) ∂(iid n (erLaw x c)) :=
    Finset.sum_nonneg fun i _ => (M.scaled hd).integral_low_nonneg hx hx1 hc ha i
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hc).le
  have h5 := mul_le_mul_of_nonneg_left (scaled_sales_le hd hdk hk M hF) hc0
  have h6 : (M.scaled hd).revR ha1 (erLaw x c) ≤ c * P.κ + (1 - c) * A P x := by linarith
  have h7 : benchU n k d (erLaw x c) = d * (c * P.κ + (1 - c) * W P x) := by
    rw [benchU_eq hd hdk hk hF]
    simp only [avg]
    have e1 : Bench n (par n k d hd hdk hk).m (erLaw x c) = _ := Bench_erLaw hx hx1 hc hmn.le ha
    have e2 : Bench n ((par n k d hd hdk hk).m + 1) (erLaw x c) = _ := Bench_erLaw hx hx1 hc hmn ha
    rw [e1, e2]; unfold W avg Par.κ; push_cast; simp only [hP, par]; ring
  rw [h7]
  have h8 := mul_le_mul_of_nonneg_left h6 h0.le
  unfold psi; nlinarith

/-! ### Lotteries over the two formats, in units -/

open scoped Classical in
/-- The quantity of buyer `i` at realized coins: `d` units if she wins with `⌊k/d⌋` slots, the units that
are left if she wins only with one more slot, and nothing otherwise (see `unitQty_eq`). -/
noncomputable def unitQty (k d : ℕ) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : ℕ :=
  (if lotteryWins (k / d) ω v i then d - k % d else 0) +
    if lotteryWins (k / d + 1) ω v i then k % d else 0

/-- Each of the first `k mod d` units is charged at its critical bid with one more slot, and each other
unit at its critical bid with `⌊k/d⌋` slots. -/
noncomputable def unitPay (k d : ℕ) (a b : ℝ) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ((d - k % d : ℕ) : ℝ) * critPay a b (lotteryWins (k / d) ω) v i +
    ((k % d : ℕ) : ℝ) * critPay a b (lotteryWins (k / d + 1) ω) v i

theorem lotteryWins_mono {j l : ℕ} (hjl : j ≤ l) {ω : (Bool × ℝ) × Equiv.Perm (Fin n)} {v : Fin n → ℝ}
    {i : Fin n} (h : lotteryWins j ω v i) : lotteryWins l ω v i := by
  unfold lotteryWins poolWins vickWins at *
  split_ifs at h ⊢
  · rcases h with h | h
    · exact Or.inl ⟨h.1, h.2.trans_le hjl⟩
    · exact Or.inr ⟨h.1, h.2.trans_le hjl⟩
  · exact ⟨h.1, h.2.trans_le hjl⟩

open scoped Classical in
theorem unitQty_eq (hd : 1 ≤ d) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    unitQty k d ω v i = if lotteryWins (k / d) ω v i then d else
      if lotteryWins (k / d + 1) ω v i then k % d else 0 := by
  have := Nat.mod_lt k hd
  unfold unitQty
  by_cases h : lotteryWins (k / d) ω v i
  · rw [if_pos h, if_pos h, if_pos (lotteryWins_mono (Nat.le_succ _) h)]; omega
  · rw [if_neg h, if_neg h, zero_add]

theorem unitQty_cast (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    (unitQty k d ω v i : ℝ) =
      ((d - k % d : ℕ) : ℝ) * Set.indicator {j | lotteryWins (k / d) ω v j} (fun _ => (1 : ℝ)) i +
      ((k % d : ℕ) : ℝ) * Set.indicator {j | lotteryWins (k / d + 1) ω v j} (fun _ => (1 : ℝ)) i := by
  classical
  unfold unitQty Set.indicator
  simp only [Set.mem_setOf_eq]
  push_cast
  split_ifs <;> simp

theorem unit_ic (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ box n a b) (i : Fin n)
    {z : ℝ} (hz : z ∈ Set.Icc a b) :
    v i * unitQty k d ω (Function.update v i z) i - unitPay k d a b ω (Function.update v i z) i ≤
      v i * unitQty k d ω v i - unitPay k d a b ω v i := by
  have h1 := mul_le_mul_of_nonneg_left (crit_ic (W := lotteryWins (k / d) ω) (monoRule_lottery ω) hv i hz)
    (Nat.cast_nonneg (α := ℝ) (d - k % d))
  have h2 := mul_le_mul_of_nonneg_left (crit_ic (W := lotteryWins (k / d + 1) ω) (monoRule_lottery ω) hv i hz)
    (Nat.cast_nonneg (α := ℝ) (k % d))
  rw [unitQty_cast, unitQty_cast]; unfold unitPay
  linarith

theorem unit_ir (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ box n a b) (i : Fin n) :
    0 ≤ v i * unitQty k d ω v i - unitPay k d a b ω v i := by
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (d - k % d))
    (crit_ir (W := lotteryWins (k / d) ω) hv i)
  have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k % d))
    (crit_ir (W := lotteryWins (k / d + 1) ω) hv i)
  rw [unitQty_cast]; unfold unitPay; linarith

theorem measurable_unitQty (i : Fin n) :
    Measurable fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) => unitQty k d z.1 z.2 i := by
  classical
  unfold unitQty
  exact (Measurable.ite (measurableSet_lotteryWins i) measurable_const measurable_const).add
    (Measurable.ite (measurableSet_lotteryWins i) measurable_const measurable_const)

theorem measurable_unitPay (hab : a ≤ b) (i : Fin n) :
    Measurable fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) =>
      unitPay k d a b z.1 z.2 i := by
  unfold unitPay
  exact ((measurable_critPay hab measurableSet_lotteryWins monoRule_lottery i).const_mul _).add
    ((measurable_critPay hab measurableSet_lotteryWins monoRule_lottery i).const_mul _)

theorem integrable_critPay (ha : 0 ≤ a) (hab : a ≤ b) (ℓ : Lottery a b) (j : ℕ) (v : Fin n → ℝ)
    (i : Fin n) : Integrable (fun ω => critPay a b (lotteryWins j ω) v i)
      (ℓ.coinLaw.prod (permLaw n)) := by
  refine Integrable.of_bound (C := b) (((measurable_critPay hab measurableSet_lotteryWins
    monoRule_lottery i).comp (measurable_id.prodMk measurable_const :
      Measurable fun ω : (Bool × ℝ) × Equiv.Perm (Fin n) => (ω, v))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  have := critPay_mem (W := lotteryWins j ω) ha hab v i
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

theorem unitQty_le (hd : 1 ≤ d) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    unitQty k d ω v i ≤ d := by
  classical
  have := Nat.mod_lt k hd
  rw [unitQty_eq hd]; split_ifs <;> omega

theorem integrable_unitQty (hd : 1 ≤ d) (ℓ : Lottery a b) (v : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    Integrable (fun ω => y * (unitQty k d ω v i : ℝ)) (ℓ.coinLaw.prod (permLaw n)) := by
  have hm : Measurable fun ω : (Bool × ℝ) × Equiv.Perm (Fin n) => (unitQty k d ω v i : ℝ) :=
    (measurable_from_nat (f := fun j : ℕ => (j : ℝ))).comp ((measurable_unitQty i).comp
      (measurable_id.prodMk measurable_const))
  refine Integrable.const_mul (Integrable.of_bound (C := (d : ℝ)) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)) _
  rw [Real.norm_eq_abs, Nat.abs_cast]; exact_mod_cast unitQty_le hd ω v i

theorem unitQty_sum (hd : 1 ≤ d) (hk : k < n * d) (ω : (Bool × ℝ) × Equiv.Perm (Fin n))
    (v : Fin n → ℝ) : ∑ i, unitQty k d ω v i ≤ k := by
  classical
  have hmn : k / d < n := (Nat.div_lt_iff_lt_mul hd).2 hk
  have c1 := lotteryWins_cap hmn.le ω v
  have c2 := lotteryWins_cap (k := k / d + 1) hmn ω v
  rw [Set.ncard_eq_toFinset_card'] at c1 c2
  have e : ∀ (j q : ℕ), ∑ i, (if lotteryWins j ω v i then q else 0) =
      #({i | lotteryWins j ω v i} : Set (Fin n)).toFinset * q := by
    intro j q; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 2; ext; simp
  unfold unitQty
  rw [Finset.sum_add_distrib, e, e]
  have hr := Nat.mod_lt k hd
  have h3 := Nat.div_add_mod k d
  have h1 := Nat.mul_le_mul_right (d - k % d) c1
  have h2 := Nat.mul_le_mul_right (k % d) c2
  have h4 : k / d * (d - k % d) + (k / d + 1) * (k % d) = k := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hr
    have : d - k % d = s + 1 := by omega
    rw [this]
    calc _ = (k % d + s + 1) * (k / d) + k % d := by ring
      _ = d * (k / d) + k % d := by rw [← hs]
      _ = k := h3
  omega

/-- The auction that draws a format, a threshold and a priority order, and serves the buyers in the
resulting order with up to `d` units each. -/
noncomputable def unitAuction (hd : 1 ≤ d) (hk : k < n * d) (ha : 0 ≤ a) (hab : a ≤ b)
    (ℓ : Lottery a b) : UnitCoinMechanism n k d a b where
  Ω := (Bool × ℝ) × Equiv.Perm (Fin n)
  μ := ℓ.coinLaw.prod (permLaw n)
  qty := unitQty k d
  pay := unitPay k d a b
  meas_qty := measurable_unitQty
  meas_pay := measurable_unitPay hab
  qty_le ω v _ i := unitQty_le hd ω v i
  feasible ω v _ := unitQty_sum hd hk ω v
  integrable_pay v _ i := ((integrable_critPay ha hab ℓ _ v i).const_mul _).add
    ((integrable_critPay ha hab ℓ _ v i).const_mul _)
  ic v hv i z hz := by
    have hq := fun v' : Fin n → ℝ => integrable_unitQty (k := k) hd ℓ v' i (v i)
    have hp : ∀ v : Fin n → ℝ, Integrable (fun ω => unitPay k d a b ω v i)
        (ℓ.coinLaw.prod (permLaw n)) := fun v =>
      ((integrable_critPay ha hab ℓ _ v i).const_mul _).add
        ((integrable_critPay ha hab ℓ _ v i).const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hq _) (hp _),
      ← integral_sub (hq v) (hp v)]
    exact integral_mono ((hq _).sub (hp _)) ((hq v).sub (hp v)) fun ω => unit_ic ω hv i hz
  ir v hv i := by
    have hq := integrable_unitQty (k := k) hd ℓ v i (v i)
    have hp : Integrable (fun ω => unitPay k d a b ω v i) (ℓ.coinLaw.prod (permLaw n)) :=
      ((integrable_critPay ha hab ℓ _ v i).const_mul _).add
        ((integrable_critPay ha hab ℓ _ v i).const_mul _)
    rw [← integral_const_mul, ← integral_sub hq hp]
    exact integral_nonneg fun ω => unit_ir ω hv i

theorem unitAuction_truthful (ha : 0 ≤ a) (hab : a ≤ b) (ℓ : Lottery a b) :
    (unitAuction hd hk ha hab ℓ).ExPostTruthful := fun ω _ hv i =>
  ⟨fun _ hz => unit_ic ω hv i hz, unit_ir ω hv i⟩

/-- The loss of a lottery is `d` times the average of its losses with `⌊k/d⌋` and `⌊k/d⌋+1` units under
unit demand. -/
theorem lossU_unitAuction (ha : 0 ≤ a) (hab : a ≤ b) (ℓ : Lottery a b) (lam : ℝ) {F : Measure ℝ}
    (hF : IsLaw a b F) : lossU lam (unitAuction hd hk ha hab ℓ).toUnit F =
      ((d * lotLoss (par n k d hd hdk hk) a b lam ℓ F : ℝ) : EReal) := by
  have hmn : k / d < n := (Nat.div_lt_iff_lt_mul hd).2 hk
  have hr : ((d - k % d : ℕ) : ℝ) = d - (k % d : ℕ) := Nat.cast_sub (Nat.mod_lt k hd).le
  have e : ∀ v, ∑ i, (unitAuction hd hk ha hab ℓ).toUnit.p v i =
      (d - (k % d : ℕ)) * ∑ i, (lotteryAuction ha hab hmn.le ℓ).toMechanism.p v i +
      (k % d : ℕ) * ∑ i, (lotteryAuction ha hab (Nat.succ_le_of_lt hmn) ℓ).toMechanism.p v i := by
    intro v
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∫ ω, unitPay k d a b ω v i ∂(ℓ.coinLaw.prod (permLaw n)) = _
    unfold unitPay
    rw [integral_add ((integrable_critPay ha hab ℓ _ v i).const_mul _)
      ((integrable_critPay ha hab ℓ _ v i).const_mul _), integral_const_mul, integral_const_mul, hr]
    rfl
  have i1 := integrable_sum_p_lottery ha hab hmn.le ℓ hF
  have i2 := integrable_sum_p_lottery ha hab (Nat.succ_le_of_lt hmn) ℓ hF
  unfold lossU RevU
  simp_rw [e]
  have i3 : Integrable (fun v =>
      (d - (k % d : ℕ) : ℝ) * ∑ i, (lotteryAuction ha hab hmn.le ℓ).toMechanism.p v i +
      ((k % d : ℕ) : ℝ) * ∑ i, (lotteryAuction ha hab (Nat.succ_le_of_lt hmn) ℓ).toMechanism.p v i)
      (iid n F) := (i1.const_mul _).add (i2.const_mul _)
  rw [eexp_of_integrable i3,
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    revenue_lottery ha hab hmn.le ℓ hF, revenue_lottery ha hab (Nat.succ_le_of_lt hmn) ℓ hF,
    benchU_eq hd hdk hk hF, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  unfold lotLoss
  rw [d_mul_avg, d_mul_avg]
  unfold RMUA.lotLoss; simp only [par]; ring

end model

/-- The saddle point argument. -/
theorem saddle_valueU {lam : ℝ} {M : UnitMechanism n k d a b} {F : Measure ℝ} (hF : F ∈ Laws a b)
    {V : EReal} (h1 : ∀ F' ∈ Laws a b, lossU lam M F' ≤ V)
    (h2 : ∀ M' : UnitMechanism n k d a b, V ≤ lossU lam M' F) :
    valueU n k d a b lam = V ∧ worstLossU lam M = V ∧ IsOptimalU lam M ∧
      ∀ M' : UnitMechanism n k d a b, IsOptimalU lam M' →
        lossU lam M' F = V ∧ worstLossU lam M' = V := by
  have hle : ∀ M' : UnitMechanism n k d a b, V ≤ worstLossU lam M' := fun M' =>
    (h2 M').trans (le_iSup₂ (f := fun F' _ => lossU lam M' F') F hF)
  have hwl : worstLossU lam M = V := le_antisymm (iSup₂_le h1) (hle M)
  have hv : valueU n k d a b lam = V :=
    le_antisymm (hwl ▸ iInf_le (fun M' => worstLossU lam M') M) (le_iInf hle)
  refine ⟨hv, hwl, hwl.trans hv.symm, fun M' hM' => ?_⟩
  have h3 : worstLossU lam M' = V := hM'.trans hv
  exact ⟨le_antisymm (h3 ▸ le_iSup₂ (f := fun F' _ => lossU lam M' F') F hF) (h2 M'), h3⟩

end RMUA.Dem
