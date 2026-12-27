import RobustMultiUnitAuctions.IID

/-!
# The model (Section 2)

* `Laws a b` : all Borel probability laws on `[a,b]`.
* `Mechanism n k a b` : the class `𝓜`, described by expected allocations and payments at every
  profile of reports.
* `CoinMechanism n k a b` : a mechanism together with its randomization. Every coin mechanism induces
  a `Mechanism`, and `Implement.lean` shows that conversely every `Mechanism` is induced by one.
* `loss`, `value`, `ratio` : the performance measures, with values in the extended reals, since
  payments need not be integrable over profiles.
-/

namespace RMUA
open Finset MeasureTheory Set

/-- `F` is a Borel probability law concentrated on `[a,b]`. -/
structure IsLaw (a b : ℝ) (F : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure F
  supp : F (Set.Icc a b)ᶜ = 0

/-- The set `𝓕` of marginals. -/
def Laws (a b : ℝ) : Set (Measure ℝ) := {F | IsLaw a b F}

/-- Profiles of reports in `[a,b]^n`. -/
def box (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) := {v | ∀ i, v i ∈ Set.Icc a b}

/-- A direct mechanism in expectation over its own coins: DSIC and ex post IR at every profile. The
functions are defined on `ℝ^n` for convenience; only their values on `[a,b]^n` are restricted. -/
structure Mechanism (n k : ℕ) (a b : ℝ) where
  /-- probability that buyer `i` receives a unit -/
  x : (Fin n → ℝ) → Fin n → ℝ
  /-- expected payment of buyer `i` -/
  p : (Fin n → ℝ) → Fin n → ℝ
  meas_x : ∀ i, Measurable fun v => x v i
  meas_p : ∀ i, Measurable fun v => p v i
  x_nonneg : ∀ v ∈ box n a b, ∀ i, 0 ≤ x v i
  x_le_one : ∀ v ∈ box n a b, ∀ i, x v i ≤ 1
  feasible : ∀ v ∈ box n a b, ∑ i, x v i ≤ k
  ic : ∀ v ∈ box n a b, ∀ i, ∀ z ∈ Set.Icc a b,
    v i * x (Function.update v i z) i - p (Function.update v i z) i ≤ v i * x v i - p v i
  ir : ∀ v ∈ box n a b, ∀ i, 0 ≤ v i * x v i - p v i

/-- A mechanism with explicit coins `ω ~ μ`, drawn independently of the values. At every coin
realization at most `k` distinct buyers are served. -/
structure CoinMechanism (n k : ℕ) (a b : ℝ) where
  /-- the coins -/
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  /-- the law of the coins -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- the set of buyers served -/
  win : Ω → (Fin n → ℝ) → Set (Fin n)
  /-- realized payments -/
  pay : Ω → (Fin n → ℝ) → Fin n → ℝ
  meas_win : ∀ i, MeasurableSet {z : Ω × (Fin n → ℝ) | i ∈ win z.1 z.2}
  meas_pay : ∀ i, Measurable fun z : Ω × (Fin n → ℝ) => pay z.1 z.2 i
  feasible : ∀ ω, ∀ v ∈ box n a b, (win ω v).ncard ≤ k
  integrable_pay : ∀ v ∈ box n a b, ∀ i, Integrable (fun ω => pay ω v i) μ
  ic : ∀ v ∈ box n a b, ∀ i, ∀ z ∈ Set.Icc a b,
    v i * μ.real {ω | i ∈ win ω (Function.update v i z)}
        - ∫ ω, pay ω (Function.update v i z) i ∂μ
      ≤ v i * μ.real {ω | i ∈ win ω v} - ∫ ω, pay ω v i ∂μ
  ir : ∀ v ∈ box n a b, ∀ i, 0 ≤ v i * μ.real {ω | i ∈ win ω v} - ∫ ω, pay ω v i ∂μ

attribute [instance] CoinMechanism.mΩ CoinMechanism.prob

variable {n k : ℕ} {a b : ℝ}

theorem CoinMechanism.measurableSet_section (M : CoinMechanism n k a b) (v : Fin n → ℝ) (i : Fin n) :
    MeasurableSet {ω | i ∈ M.win ω v} :=
  (measurable_id.prodMk measurable_const : Measurable fun ω : M.Ω => (ω, v)) (M.meas_win i)

/-- The expected allocation and payment rules of a coin mechanism. -/
noncomputable def CoinMechanism.toMechanism (M : CoinMechanism n k a b) : Mechanism n k a b where
  x v i := M.μ.real {ω | i ∈ M.win ω v}
  p v i := ∫ ω, M.pay ω v i ∂M.μ
  meas_x i := (measurable_measure_prodMk_right (M.meas_win i)).ennreal_toReal
  meas_p i := ((M.meas_pay i).stronglyMeasurable.integral_prod_left').measurable
  x_nonneg _ _ _ := measureReal_nonneg
  x_le_one _ _ _ := measureReal_le_one
  feasible v hv := by
    classical
    have h1 : ∀ i, M.μ.real {ω | i ∈ M.win ω v} =
        ∫ ω, ({ω | i ∈ M.win ω v} : Set M.Ω).indicator (fun _ => (1 : ℝ)) ω ∂M.μ := fun i => by
      rw [integral_indicator_const _ (M.measurableSet_section v i), smul_eq_mul, mul_one]
    simp_rw [h1]
    rw [← integral_finset_sum _ fun i _ =>
      (integrable_const _).indicator (M.measurableSet_section v i)]
    calc _ ≤ ∫ _ω, (k : ℝ) ∂M.μ := by
          refine integral_mono (integrable_finset_sum _ fun i _ =>
            (integrable_const _).indicator (M.measurableSet_section v i)) (integrable_const _)
            fun ω => ?_
          have h2 := M.feasible ω v hv
          rw [Set.ncard_eq_toFinset_card'] at h2
          have h3 : ∑ i, ({ω | i ∈ M.win ω v} : Set M.Ω).indicator (fun _ => (1 : ℝ)) ω =
              (#(M.win ω v).toFinset : ℝ) := by
            simp only [Set.indicator, Set.mem_setOf_eq]
            rw [← sum_filter]; simp
          beta_reduce
          rw [h3]; exact_mod_cast h2
      _ = k := by simp
  ic := M.ic
  ir := M.ir

/-- A mechanism is standard if it never serves a buyer with a bid strictly below `v^{(k)}`. -/
def Mechanism.IsStandard (M : Mechanism n k a b) : Prop :=
  ∀ v ∈ box n a b, ∀ i, v i < ordStat v k → M.x v i = 0

/-- The class `𝓜_std`. -/
def standard (n k : ℕ) (a b : ℝ) : Set (Mechanism n k a b) := {M | M.IsStandard}

/-- Expected revenue of the oracle, `Bench(F)=E ∑_{j≤k} v^{(j)}`. -/
noncomputable def Bench (n k : ℕ) (F : Measure ℝ) : ℝ := ∫ v, topSum k v ∂(iid n F)

/-- The extended Lebesgue expectation `E f⁺ - E f⁻ ∈ [-∞,∞]`. It is used only when at least one part
is finite. -/
noncomputable def eexp {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : EReal :=
  ((∫⁻ z, ENNReal.ofReal (f z) ∂μ : ENNReal) : EReal) -
    ((∫⁻ z, ENNReal.ofReal (-f z) ∂μ : ENNReal) : EReal)

/-- Expected revenue `Rev(M,F)`, an element of `[-∞,∞)`. -/
noncomputable def Rev (M : Mechanism n k a b) (F : Measure ℝ) : EReal :=
  eexp (iid n F) fun v => ∑ i, M.p v i

/-- The `λ`-regret `λ Bench(F) - Rev(M,F) ∈ (-∞,∞]`. -/
noncomputable def loss (lam : ℝ) (M : Mechanism n k a b) (F : Measure ℝ) : EReal :=
  ((lam * Bench n k F : ℝ) : EReal) - Rev M F

/-- Worst-case loss of a mechanism. -/
noncomputable def worstLoss (lam : ℝ) (M : Mechanism n k a b) : EReal :=
  ⨆ F ∈ Laws a b, loss lam M F

/-- The minimax value of a class of mechanisms. -/
noncomputable def value (lam : ℝ) (𝓒 : Set (Mechanism n k a b)) : EReal :=
  ⨅ M ∈ 𝓒, worstLoss lam M

/-- Worst-case ratio of a mechanism over laws with a positive benchmark. -/
noncomputable def worstRatio (M : Mechanism n k a b) : EReal :=
  ⨅ F ∈ {F | F ∈ Laws a b ∧ 0 < Bench n k F}, Rev M F / ((Bench n k F : ℝ) : EReal)

/-- The maximin revenue ratio of a class. -/
noncomputable def ratio (𝓒 : Set (Mechanism n k a b)) : EReal := ⨆ M ∈ 𝓒, worstRatio M

/-- `M` attains the minimax value of the class `𝓒`. -/
def IsOptimal (lam : ℝ) (𝓒 : Set (Mechanism n k a b)) (M : Mechanism n k a b) : Prop :=
  M ∈ 𝓒 ∧ worstLoss lam M = value lam 𝓒

/-! ### Extended expectations -/

theorem eexp_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : eexp μ f = ((∫ z, f z ∂μ : ℝ) : EReal) := by
  have h1 : ∫⁻ z, ENNReal.ofReal (f z) ∂μ ≠ ⊤ := hf.lintegral_lt_top.ne
  have h2 : ∫⁻ z, ENNReal.ofReal (-f z) ∂μ ≠ ⊤ := hf.neg.lintegral_lt_top.ne
  unfold eexp
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]

theorem eexp_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (h : ∀ᵐ z ∂μ, f z ≤ g z) : eexp μ f ≤ eexp μ g := by
  unfold eexp
  refine EReal.sub_le_sub ?_ ?_
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae (h.mono fun z hz =>
      ENNReal.ofReal_le_ofReal hz))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae (h.mono fun z hz =>
      ENNReal.ofReal_le_ofReal (by linarith)))

/-! ### Elementary facts about laws -/

theorem IsLaw.ae_mem {F : Measure ℝ} (hF : IsLaw a b F) : ∀ᵐ t ∂F, t ∈ Set.Icc a b := by
  rw [ae_iff]; exact hF.supp

theorem IsLaw.ae_box {F : Measure ℝ} (hF : IsLaw a b F) : ∀ᵐ v ∂(iid n F), v ∈ box n a b := by
  haveI := hF.prob
  have : ∀ i : Fin n, ∀ᵐ v ∂(iid n F), v i ∈ Set.Icc a b := fun i =>
    (measurePreserving_eval (fun _ : Fin n => F) i).quasiMeasurePreserving.ae hF.ae_mem
  exact ae_all_iff.2 this

theorem isLaw_dirac {t : ℝ} (ht : t ∈ Set.Icc a b) : IsLaw a b (Measure.dirac t) :=
  ⟨inferInstance, by rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [ht]⟩

theorem box_update {v : Fin n → ℝ} (hv : v ∈ box n a b) (i : Fin n) {z : ℝ}
    (hz : z ∈ Set.Icc a b) : Function.update v i z ∈ box n a b := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hz
  · rw [Function.update_of_ne h]; exact hv j

theorem integrable_topSum {F : Measure ℝ} (hF : IsLaw a b F) (hk : k ≤ n) :
    Integrable (fun v => topSum k v) (iid n F) := by
  haveI := hF.prob
  refine Integrable.of_bound (measurable_topSum k).aestronglyMeasurable (max |k * a| |k * b|) ?_
  filter_upwards [hF.ae_box (n := n)] with v hv
  have := topSum_mem_Icc hv hk
  exact abs_le_max_abs_abs this.1 this.2

end RMUA
