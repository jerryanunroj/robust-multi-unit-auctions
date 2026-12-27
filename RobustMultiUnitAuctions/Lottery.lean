import RobustMultiUnitAuctions.AuctionRevenue
import RobustMultiUnitAuctions.Averages

/-!
# Lotteries over the two auction formats and their expected revenue

A `Lottery` consists of two measures on thresholds in `[a,b]` of total mass one: `KV` for the Vickrey
format and `KP` for the pooling format. The priority order is drawn uniformly and independently.
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a b s : ℝ}

/-- `P(v > t)`. -/
noncomputable def tail (F : Measure ℝ) (t : ℝ) : ℝ := F.real (Ioi t)
/-- `P(v ≥ t)`. -/
noncomputable def wtail (F : Measure ℝ) (t : ℝ) : ℝ := F.real (Ici t)

/-- `A_P(q)=E[b_Y]`. -/
noncomputable def AP (n k : ℕ) (q : ℝ) : ℝ := binE n (bfun n k) q

section tails
variable (F : Measure ℝ)

theorem tail_nonneg (t : ℝ) : 0 ≤ tail F t := measureReal_nonneg
theorem wtail_nonneg (t : ℝ) : 0 ≤ wtail F t := measureReal_nonneg
variable [IsProbabilityMeasure F]

theorem tail_le_one (t : ℝ) : tail F t ≤ 1 := measureReal_le_one
theorem wtail_le_one (t : ℝ) : wtail F t ≤ 1 := measureReal_le_one
theorem tail_le_wtail (t : ℝ) : tail F t ≤ wtail F t := measureReal_mono Ioi_subset_Ici_self
theorem tail_mem (t : ℝ) : tail F t ∈ Set.Icc (0 : ℝ) 1 := ⟨tail_nonneg F t, tail_le_one F t⟩
theorem wtail_mem (t : ℝ) : wtail F t ∈ Set.Icc (0 : ℝ) 1 := ⟨wtail_nonneg F t, wtail_le_one F t⟩
theorem tail_antitone : Antitone (tail F) := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
theorem wtail_antitone : Antitone (wtail F) := fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h)
theorem measurable_tail : Measurable (tail F) := (tail_antitone F).measurable
theorem measurable_wtail : Measurable (wtail F) := (wtail_antitone F).measurable

theorem intervalIntegrable_comp_tail {g : ℝ → ℝ} (hg : Continuous g) (s b : ℝ) :
    IntervalIntegrable (fun t => g (tail F t)) volume s b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hg.continuousOn
  refine (intervalIntegrable_const (c := M)).mono_fun
    (hg.measurable.comp (measurable_tail F)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  exact (hM _ (tail_mem F t)).trans (le_abs_self _)

end tails

/-! ### Exchanging expectation over values and integration over price levels -/

theorem integrable_prod_cnt (F : Measure ℝ) [IsProbabilityMeasure F] (g : ℕ → ℝ) (s b : ℝ) :
    Integrable (fun z : (Fin n → ℝ) × ℝ => g (cnt (Ioi z.2) z.1))
      ((iid n F).prod (volume.restrict (Set.Ioc s b))) := by
  refine Integrable.of_bound (C := ∑ j ∈ range (n + 1), |g j|) ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact ((measurable_from_nat (f := g)).comp
      (measurable_cnt_Ioi.comp measurable_swap)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _)
      (by simp [cnt_le])

theorem integral_integral_cnt (F : Measure ℝ) [IsProbabilityMeasure F] (g : ℕ → ℝ) (hsb : s ≤ b) :
    ∫ v, (∫ t in s..b, g (cnt (Ioi t) v)) ∂(iid n F) = ∫ t in s..b, binE n g (tail F t) := by
  simp_rw [intervalIntegral.integral_of_le hsb]
  rw [integral_integral_swap (integrable_prod_cnt F g s b)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => integral_cnt F measurableSet_Ioi g)

theorem integrable_integral_cnt (F : Measure ℝ) [IsProbabilityMeasure F] (g : ℕ → ℝ) (hsb : s ≤ b) :
    Integrable (fun v => ∫ t in s..b, g (cnt (Ioi t) v)) (iid n F) := by
  simp_rw [intervalIntegral.integral_of_le hsb]
  exact (integrable_prod_cnt F g s b).integral_prod_left

theorem integrable_comp_cnt (F : Measure ℝ) [IsProbabilityMeasure F] {S : Set ℝ}
    (hS : MeasurableSet S) (g : ℕ → ℝ) : Integrable (fun v => g (cnt S v)) (iid n F) := by
  refine Integrable.of_bound (C := ∑ j ∈ range (n + 1), |g j|)
    ((measurable_from_nat (f := g)).comp (measurable_cnt hS)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _) (by simp [cnt_le])

/-- Equation (7). -/
theorem Bench_eq {F : Measure ℝ} (hF : IsLaw a b F) (hab : a ≤ b) (hk : k ≤ n) :
    Bench n k F = k * a + ∫ t in a..b, A n k (tail F t) := by
  haveI := hF.prob
  unfold Bench
  rw [integral_congr_ae (g := fun v => (k : ℝ) * a +
    ∫ t in a..b, ((min (cnt (Ioi t) v) k : ℕ) : ℝ))
    (hF.ae_box.mono fun v hv => topSum_eq hab hv hk),
    integral_add (integrable_const _)
      (integrable_integral_cnt F (fun j => ((min j k : ℕ) : ℝ)) hab),
    integral_integral_cnt F (fun j => ((min j k : ℕ) : ℝ)) hab]
  simp [A]

/-- Expected revenue of `Vick(s)`, equation (8). -/
noncomputable def RV (n k : ℕ) (b : ℝ) (F : Measure ℝ) (s : ℝ) : ℝ :=
  s * A n k (wtail F s) + ∫ t in s..b, C n k (tail F t)

/-- Expected revenue of `Pool(s)`. -/
noncomputable def RP (n k : ℕ) (a b : ℝ) (F : Measure ℝ) (s : ℝ) : ℝ :=
  k * a + (s - a) * AP n k (wtail F s) + ∫ t in s..b, C n k (tail F t)

theorem integrable_excess {F : Measure ℝ} (hF : IsLaw a b F) (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b)
    (hkn : k ≤ n) :
    Integrable (fun v : Fin n → ℝ => (k : ℝ) * max (ordStat v (k + 1) - s) 0) (iid n F) := by
  haveI := hF.prob
  exact (integrable_integral_cnt F (fun j => (k : ℝ) * (if k < j then 1 else 0)) hs.2).congr
    (hF.ae_box.mono fun v hv => (excess_eq ha hs hkn hv).symm)

theorem integral_excess {F : Measure ℝ} (hF : IsLaw a b F) (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b)
    (hkn : k ≤ n) :
    ∫ v : Fin n → ℝ, (k : ℝ) * max (ordStat v (k + 1) - s) 0 ∂(iid n F) =
      ∫ t in s..b, C n k (tail F t) := by
  haveI := hF.prob
  rw [integral_congr_ae (hF.ae_box.mono fun v hv => excess_eq ha hs hkn hv),
    integral_integral_cnt F (fun j => (k : ℝ) * (if k < j then 1 else 0)) hs.2]
  simp_rw [binE_const_mul]; rfl

theorem integral_vick {F : Measure ℝ} (hF : IsLaw a b F) (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b)
    (hkn : k ≤ n) (π : Equiv.Perm (Fin n)) :
    ∫ v, ∑ i, critPay a b (vickWins k s π) v i ∂(iid n F) = RV n k b F s := by
  haveI := hF.prob
  rw [integral_congr_ae (hF.ae_box.mono fun v hv => vick_revenue ha hs hkn π hv),
    integral_add ((integrable_comp_cnt F measurableSet_Ici
      (fun j => ((min j k : ℕ) : ℝ))).const_mul s) (integrable_excess hF ha hs hkn),
    integral_excess hF ha hs hkn, integral_const_mul,
    integral_cnt F measurableSet_Ici (fun j => ((min j k : ℕ) : ℝ))]
  rfl

theorem integral_pool {F : Measure ℝ} (hF : IsLaw a b F) (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b)
    (hkn : k ≤ n) :
    ∫ v, (∑ π : Equiv.Perm (Fin n), ∑ i, critPay a b (poolWins k s π) v i) / n.factorial
      ∂(iid n F) = RP n k a b F s := by
  haveI := hF.prob
  have h1 := (integrable_comp_cnt (n := n) F (S := Ici s) measurableSet_Ici (bfun n k)).const_mul (s - a)
  have h2 : Integrable (fun v : Fin n → ℝ => (k : ℝ) * a + (s - a) * bfun n k (cnt (Ici s) v))
    (iid n F) := (integrable_const _).add h1
  rw [integral_congr_ae (hF.ae_box.mono fun v hv => pool_revenue ha hs hkn hv),
    integral_add h2 (integrable_excess hF ha hs hkn),
    integral_excess hF ha hs hkn, integral_add (integrable_const _) h1, integral_const_mul (s - a),
    integral_cnt F measurableSet_Ici (bfun n k)]
  simp [RP, AP, wtail]

/-! ### The lottery mechanism -/

/-- Priority orders carry the discrete σ-algebra. -/
instance : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
instance : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- The uniform priority order. -/
noncomputable def permLaw (n : ℕ) : Measure (Equiv.Perm (Fin n)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure

instance : IsProbabilityMeasure (permLaw n) := by unfold permLaw; infer_instance

theorem integral_permLaw (f : Equiv.Perm (Fin n) → ℝ) :
    ∫ π, f π ∂(permLaw n) = (∑ π, f π) / n.factorial := by
  unfold permLaw
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- A lottery over thresholds and formats. -/
structure Lottery (a b : ℝ) where
  /-- law of the threshold on the event that the Vickrey format is used -/
  KV : Measure ℝ
  /-- law of the threshold on the event that the pooling format is used -/
  KP : Measure ℝ
  prob : IsProbabilityMeasure (KV + KP)
  supp : (KV + KP) (Set.Icc a b)ᶜ = 0

namespace Lottery
variable (ℓ : Lottery a b)

instance : IsProbabilityMeasure (ℓ.KV + ℓ.KP) := ℓ.prob
instance : IsFiniteMeasure ℓ.KV :=
  ⟨(Measure.le_add_right le_rfl univ).trans_lt (measure_lt_top (ℓ.KV + ℓ.KP) _)⟩
instance : IsFiniteMeasure ℓ.KP :=
  ⟨(Measure.le_add_left le_rfl univ).trans_lt (measure_lt_top (ℓ.KV + ℓ.KP) _)⟩

theorem suppV : ∀ᵐ s ∂ℓ.KV, s ∈ Set.Icc a b := by
  rw [ae_iff]
  exact le_antisymm ((Measure.le_add_right le_rfl _).trans ℓ.supp.le) (zero_le _)
theorem suppP : ∀ᵐ s ∂ℓ.KP, s ∈ Set.Icc a b := by
  rw [ae_iff]
  exact le_antisymm ((Measure.le_add_left le_rfl _).trans ℓ.supp.le) (zero_le _)

/-- The CDF of the threshold, both formats combined. -/
noncomputable def cdf (t : ℝ) : ℝ := (ℓ.KV + ℓ.KP).real (Set.Iic t)

/-- Law of (format, threshold); `true` stands for pooling. -/
noncomputable def coinLaw : Measure (Bool × ℝ) :=
  ℓ.KV.map (fun s => (false, s)) + ℓ.KP.map (fun s => (true, s))

instance : IsProbabilityMeasure ℓ.coinLaw := ⟨by
  unfold coinLaw
  rw [Measure.add_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ,
    ← Measure.add_apply]
  exact measure_univ⟩

theorem integral_coinLaw {f : Bool × ℝ → ℝ} (hf : Integrable f ℓ.coinLaw) :
    ∫ z, f z ∂ℓ.coinLaw = ∫ s, f (false, s) ∂ℓ.KV + ∫ s, f (true, s) ∂ℓ.KP := by
  have hf' := hf
  unfold coinLaw at hf ⊢
  rw [integral_add_measure hf.left_of_add_measure hf.right_of_add_measure,
    integral_map (by fun_prop) hf.left_of_add_measure.aestronglyMeasurable,
    integral_map (by fun_prop) hf.right_of_add_measure.aestronglyMeasurable]

end Lottery

/-- The winning rule of the lottery at coins `((format, threshold), priority)`. -/
def lotteryWins (k : ℕ) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  if ω.1.1 = true then poolWins k ω.1.2 ω.2 v i else vickWins k ω.1.2 ω.2 v i

theorem lotteryWins_false (s : ℝ) (π : Equiv.Perm (Fin n)) :
    lotteryWins k ((false, s), π) = vickWins k s π := by ext v i; simp [lotteryWins]
theorem lotteryWins_true (s : ℝ) (π : Equiv.Perm (Fin n)) :
    lotteryWins k ((true, s), π) = poolWins k s π := by ext v i; simp [lotteryWins]

theorem measurable_card_filter {α : Type*} [MeasurableSpace α] {P : Fin n → α → Prop}
    [∀ z, DecidablePred fun j => P j z] (h : ∀ j, MeasurableSet {z | P j z}) :
    Measurable fun z => #{j | P j z} := by
  classical
  have : (fun z => #{j | P j z}) = fun z => ∑ j, if P j z then 1 else 0 := by
    ext z; rw [card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite (h j) measurable_const measurable_const

/-- The coins together with a profile. -/
abbrev CP (n : ℕ) := ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ)

theorem meas_thr : Measurable fun z : CP n => z.1.1.2 := by fun_prop
theorem meas_bid (i : Fin n) : Measurable fun z : CP n => z.2 i := by fun_prop

theorem measurableSet_beats (i j : Fin n) :
    MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | beats z.2 z.1.2 j i} := by
  have hp : MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) |
      z.1.2 j < z.1.2 i} :=
    (measurable_snd.comp measurable_fst) (MeasurableSet.of_discrete (s := {π : Equiv.Perm (Fin n) | π j < π i}))
  exact (measurableSet_lt (meas_bid i) (meas_bid j)).union
    ((measurableSet_eq_fun (meas_bid j) (meas_bid i)).inter hp)

theorem measurableSet_vickWins (i : Fin n) :
    MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) |
      vickWins k z.1.1.2 z.1.2 z.2 i} := by
  classical
  unfold vickWins
  refine (measurableSet_le meas_thr (meas_bid i)).inter ?_
  exact (measurable_card_filter (P := fun j (z : CP n) => z.1.1.2 ≤ z.2 j ∧ beats z.2 z.1.2 j i)
    fun j => (measurableSet_le meas_thr (meas_bid j)).inter (measurableSet_beats i j))
    (measurableSet_Iio (a := k))

theorem measurableSet_poolWins (i : Fin n) :
    MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) |
      poolWins k z.1.1.2 z.1.2 z.2 i} := by
  classical
  have hp : ∀ j, MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) |
      z.1.2 j < z.1.2 i} := fun j =>
    (measurable_snd.comp measurable_fst) (MeasurableSet.of_discrete (s := {π : Equiv.Perm (Fin n) | π j < π i}))
  refine (measurableSet_vickWins i).union ((measurableSet_lt (meas_bid i) meas_thr).inter ?_)
  refine (Measurable.add
    (measurable_card_filter (P := fun j (z : CP n) => z.1.1.2 ≤ z.2 j) fun j => ?_)
    (measurable_card_filter (P := fun j (z : CP n) => z.2 j < z.1.1.2 ∧ z.1.2 j < z.1.2 i)
      fun j => ?_)) (measurableSet_Iio (a := k))
  · exact measurableSet_le meas_thr (meas_bid j)
  · exact (measurableSet_lt (meas_bid j) meas_thr).inter (hp j)

theorem measurableSet_lotteryWins (i : Fin n) :
    MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) |
      lotteryWins k z.1 z.2 i} := by
  classical
  have hb : MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | z.1.1.1 = true} :=
    (by fun_prop : Measurable fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) => z.1.1.1)
      (measurableSet_singleton true)
  have : {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | lotteryWins k z.1 z.2 i} =
      ({z | z.1.1.1 = true} ∩ {z | poolWins k z.1.1.2 z.1.2 z.2 i}) ∪
      ({z | z.1.1.1 = true}ᶜ ∩ {z | vickWins k z.1.1.2 z.1.2 z.2 i}) := by
    ext z
    simp only [lotteryWins, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    split_ifs with h <;> simp [h]
  rw [this]
  exact (hb.inter (measurableSet_poolWins i)).union (hb.compl.inter (measurableSet_vickWins i))

theorem lotteryWins_cap (hkn : k ≤ n) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    {i | lotteryWins k ω v i}.ncard ≤ k := by
  unfold lotteryWins
  split_ifs
  · rw [ncard_poolWins]; exact min_le_left _ _
  · rw [ncard_vickWins]; exact min_le_right _ _

theorem monoRule_lottery (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) :
    MonoRule a b (lotteryWins k ω) := by
  unfold lotteryWins
  split_ifs
  · exact monoRule_pool _
  · exact monoRule_vick _

/-- The auction that draws a format and a threshold from `ℓ` and an independent uniform priority. -/
noncomputable def lotteryAuction (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b) :
    CoinMechanism n k a b :=
  critMech ha hab (ℓ.coinLaw.prod (permLaw n)) (lotteryWins k) measurableSet_lotteryWins
    (fun ω v _ => lotteryWins_cap hkn ω v) monoRule_lottery

/-- The payment of the lottery auction at realized coins. -/
noncomputable def lotPay (k : ℕ) (a b : ℝ) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) : ℝ :=
  ∑ i, critPay a b (lotteryWins k ω) v i

theorem measurable_lotPay (hab : a ≤ b) :
    Measurable fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) => lotPay k a b z.1 z.2 :=
  Finset.measurable_sum _ fun i _ =>
    measurable_critPay hab measurableSet_lotteryWins monoRule_lottery i

theorem lotPay_mem (ha : 0 ≤ a) (hab : a ≤ b) (ω : (Bool × ℝ) × Equiv.Perm (Fin n))
    (v : Fin n → ℝ) : lotPay k a b ω v ∈ Set.Icc 0 (n * b) := by
  unfold lotPay
  refine ⟨Finset.sum_nonneg fun i _ => (critPay_mem ha hab v i).1, ?_⟩
  calc _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => (critPay_mem ha hab v i).2
    _ = _ := by simp

theorem integrable_lotPay (ha : 0 ≤ a) (hab : a ≤ b) (ℓ : Lottery a b) (F : Measure ℝ)
    [IsProbabilityMeasure F] :
    Integrable (fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) => lotPay k a b z.1 z.2)
      ((ℓ.coinLaw.prod (permLaw n)).prod (iid n F)) := by
  refine Integrable.of_bound (C := n * b) (measurable_lotPay hab).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have := lotPay_mem (k := k) ha hab z.1 z.2
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

theorem sum_p_lotteryAuction (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b)
    (v : Fin n → ℝ) : ∑ i, (lotteryAuction ha hab hkn ℓ).toMechanism.p v i =
      ∫ ω, lotPay k a b ω v ∂(ℓ.coinLaw.prod (permLaw n)) := by
  unfold lotPay
  rw [integral_finset_sum]
  · rfl
  · intro i _
    refine Integrable.of_bound (C := b) (((measurable_critPay hab measurableSet_lotteryWins
      monoRule_lottery i).comp (measurable_id.prodMk measurable_const :
        Measurable fun ω : (Bool × ℝ) × Equiv.Perm (Fin n) => (ω, v))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    have := critPay_mem (W := lotteryWins k ω) ha hab v i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

theorem integrable_sum_p_lottery (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b)
    {F : Measure ℝ} (hF : IsLaw a b F) :
    Integrable (fun v => ∑ i, (lotteryAuction ha hab hkn ℓ).toMechanism.p v i) (iid n F) := by
  haveI := hF.prob
  simp_rw [sum_p_lotteryAuction ha hab hkn ℓ]
  exact (integrable_lotPay ha hab ℓ F).integral_prod_right

/-- The expected revenue of a lottery is the average of the revenues in (8) and its pooling
analogue. No continuity of `F` or of the lottery is needed. -/
theorem revenue_lottery (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b)
    {F : Measure ℝ} (hF : IsLaw a b F) :
    ∫ v, ∑ i, (lotteryAuction ha hab hkn ℓ).toMechanism.p v i ∂(iid n F) =
      ∫ s, RV n k b F s ∂ℓ.KV + ∫ s, RP n k a b F s ∂ℓ.KP := by
  haveI := hF.prob
  simp_rw [sum_p_lotteryAuction ha hab hkn ℓ]
  have hint := integrable_lotPay (n := n) (k := k) ha hab ℓ F
  rw [← integral_integral_swap (f := fun ω v => lotPay k a b ω v) hint]
  have h2 := hint.integral_prod_left
  simp only at h2
  rw [integral_prod _ h2]
  have h3 := h2.integral_prod_left
  rw [ℓ.integral_coinLaw h3]
  congr 1
  · refine integral_congr_ae (ℓ.suppV.mono fun s hs => ?_)
    have : ∀ π : Equiv.Perm (Fin n), ∫ v, lotPay k a b ((false, s), π) v ∂(iid n F) =
        RV n k b F s := fun π => by
      rw [← integral_vick hF ha hs hkn π]; simp [lotPay, lotteryWins_false]
    simp [this]
  · refine integral_congr_ae (ℓ.suppP.mono fun s hs => ?_)
    beta_reduce
    rw [integral_permLaw, ← integral_pool hF ha hs hkn, integral_div, integral_finset_sum]
    · simp [lotPay, lotteryWins_true]
    · intro π _
      refine Integrable.of_bound (C := n * b) ?_ (Filter.Eventually.of_forall fun v => ?_)
      · have := (measurable_lotPay (n := n) (k := k) hab).comp (measurable_const.prodMk measurable_id :
          Measurable fun v : Fin n → ℝ => (((true, s), π), v))
        have e : ((fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) => lotPay k a b z.1 z.2) ∘
          fun v => (((true, s), π), v)) = fun v => ∑ i, critPay a b (poolWins k s π) v i := by
          ext v; simp [lotPay, lotteryWins_true]
        rw [e] at this
        exact this.aestronglyMeasurable
      · have := lotPay_mem (n := n) (k := k) ha hab ((true, s), π) v
        have e : lotPay k a b ((true, s), π) v = ∑ i, critPay a b (poolWins k s π) v i := by
          simp [lotPay, lotteryWins_true]
        rw [e] at this
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

/-- Real-valued loss of a lottery. -/
noncomputable def lotLoss (n k : ℕ) (a b lam : ℝ) (ℓ : Lottery a b) (F : Measure ℝ) : ℝ :=
  lam * Bench n k F - (∫ s, RV n k b F s ∂ℓ.KV + ∫ s, RP n k a b F s ∂ℓ.KP)

theorem loss_lottery (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b) (lam : ℝ)
    {F : Measure ℝ} (hF : IsLaw a b F) :
    loss lam (lotteryAuction ha hab hkn ℓ).toMechanism F = (lotLoss n k a b lam ℓ F : ℝ) := by
  unfold loss Rev lotLoss
  rw [eexp_of_integrable (integrable_sum_p_lottery ha hab hkn ℓ hF),
    revenue_lottery ha hab hkn ℓ hF, EReal.coe_sub]

end RMUA
