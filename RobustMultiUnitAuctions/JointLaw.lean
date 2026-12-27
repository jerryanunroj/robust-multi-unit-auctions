import RobustMultiUnitAuctions.DependenceLevel
import RobustMultiUnitAuctions.Theorem1

/-!
# Joint laws of the values and positive dependence (Section 3.2, Proposition 1)

* `IsJointLaw n a b H` : `H` is a Borel probability law of the profile, concentrated on `[a,b]^n`.
* `Exchangeable`, `Affiliated` : affiliation in the sense of Milgrom and Weber, on all sublattices.
* `CondIID` : i.i.d. conditional on a common state.
* `PositivelyDependent` : exchangeable and affiliated, or i.i.d. conditional on a common state.
* `benchJ`, `RevJ`, `lossJ`, … : the benchmark, revenue and loss of Section 2 under a joint law.
-/

namespace RMUA
open Finset MeasureTheory Set Filter ProbabilityTheory

variable {n k : ℕ} {a b lam t : ℝ}

/-- A Borel probability law on profiles, concentrated on `[a,b]^n`. -/
structure IsJointLaw (n : ℕ) (a b : ℝ) (H : Measure (Fin n → ℝ)) : Prop where
  prob : IsProbabilityMeasure H
  supp : H (box n a b)ᶜ = 0

/-- Permuting the buyers leaves the law unchanged. -/
def Exchangeable (H : Measure (Fin n → ℝ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), H.map (fun v i => v (σ i)) = H

/-- Any two increasing events are nonnegatively correlated conditional on any sublattice. The
condition is multiplied out, so it is also meaningful (and trivial) for sublattices of measure zero. -/
def Affiliated (H : Measure (Fin n → ℝ)) : Prop :=
  ∀ S A B : Set (Fin n → ℝ), MeasurableSet S → MeasurableSet A → MeasurableSet B →
    IsSublattice S → IsUpperSet A → IsUpperSet B →
      H (A ∩ S) * H (B ∩ S) ≤ H (A ∩ B ∩ S) * H S

/-- Values are i.i.d. conditional on a common state `ω ~ ν`, with conditional marginal `κ ω`. -/
def CondIID (H : Measure (Fin n → ℝ)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (κ : Kernel Ω ℝ),
    IsProbabilityMeasure ν ∧ IsMarkovKernel κ ∧ H = ν.bind fun ω => iid n (κ ω)

/-- The paper's notion of positive dependence. -/
def PositivelyDependent (H : Measure (Fin n → ℝ)) : Prop :=
  (Exchangeable H ∧ Affiliated H) ∨ CondIID H

/-- The joint laws from which Nature chooses in Proposition 1. -/
def DepLaws (n : ℕ) (a b : ℝ) : Set (Measure (Fin n → ℝ)) :=
  {H | IsJointLaw n a b H ∧ PositivelyDependent H}

/-- The benchmark `E_H ∑_{j≤k} v^{(j)}`. -/
noncomputable def benchJ (k : ℕ) (H : Measure (Fin n → ℝ)) : ℝ := ∫ v, topSum k v ∂H

/-- Expected revenue under a joint law. -/
noncomputable def RevJ (M : Mechanism n k a b) (H : Measure (Fin n → ℝ)) : EReal :=
  eexp H fun v => ∑ i, M.p v i

/-- The `λ`-regret under a joint law. -/
noncomputable def lossJ (lam : ℝ) (M : Mechanism n k a b) (H : Measure (Fin n → ℝ)) : EReal :=
  ((lam * benchJ k H : ℝ) : EReal) - RevJ M H

/-- Worst-case loss over a set of joint laws. -/
noncomputable def worstLossJ (𝓗 : Set (Measure (Fin n → ℝ))) (lam : ℝ) (M : Mechanism n k a b) :
    EReal := ⨆ H ∈ 𝓗, lossJ lam M H

/-- Minimax value over a set of joint laws. -/
noncomputable def valueJ (𝓗 : Set (Measure (Fin n → ℝ))) (lam : ℝ)
    (𝓒 : Set (Mechanism n k a b)) : EReal := ⨅ M ∈ 𝓒, worstLossJ 𝓗 lam M

/-- `M` attains the minimax value over joint laws. -/
def IsOptimalJ (𝓗 : Set (Measure (Fin n → ℝ))) (lam : ℝ) (𝓒 : Set (Mechanism n k a b))
    (M : Mechanism n k a b) : Prop := M ∈ 𝓒 ∧ worstLossJ 𝓗 lam M = valueJ 𝓗 lam 𝓒

/-- Worst-case ratio over joint laws with a positive benchmark. -/
noncomputable def worstRatioJ (𝓗 : Set (Measure (Fin n → ℝ))) (M : Mechanism n k a b) : EReal :=
  ⨅ H ∈ {H | H ∈ 𝓗 ∧ 0 < benchJ k H}, RevJ M H / ((benchJ k H : ℝ) : EReal)

/-- Maximin ratio over joint laws. -/
noncomputable def ratioJ (𝓗 : Set (Measure (Fin n → ℝ))) (𝓒 : Set (Mechanism n k a b)) : EReal :=
  ⨆ M ∈ 𝓒, worstRatioJ 𝓗 M

theorem lossJ_iid (M : Mechanism n k a b) (F : Measure ℝ) : lossJ lam M (iid n F) = loss lam M F :=
  rfl

/-! ### Independent draws are positively dependent -/

theorem isJointLaw_iid {F : Measure ℝ} (hF : IsLaw a b F) : IsJointLaw n a b (iid n F) := by
  haveI := hF.prob
  exact ⟨inferInstance, by have := hF.ae_box (n := n); rwa [ae_iff] at this⟩

theorem condIID_iid {F : Measure ℝ} [IsProbabilityMeasure F] : CondIID (iid n F) := by
  refine ⟨Unit, inferInstance, Measure.dirac (), Kernel.const Unit F, inferInstance, inferInstance, ?_⟩
  simp only [Kernel.const_apply]
  rw [Measure.bind_const, measure_univ, one_smul]

theorem mem_depLaws_iid {F : Measure ℝ} (hF : IsLaw a b F) : iid n F ∈ DepLaws n a b :=
  haveI := hF.prob
  ⟨isJointLaw_iid hF, Or.inr condIID_iid⟩

/-! ### Conditionally independent values -/

/-- The conditional law of the profile depends measurably on the state. -/
theorem measurable_iid_kernel {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel Ω ℝ) [IsMarkovKernel κ] :
    Measurable fun ω => iid n (κ ω) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := Set.pi univ '' Set.pi univ fun _ : Fin n => {s : Set ℝ | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => Kernel.measurable_coe κ (hs i (mem_univ i))

/-! ### Counts of high values -/

/-- The buyers in `T`, and no others, have values above `t`. -/
def exactly (T : Finset (Fin n)) (t : ℝ) : Set (Fin n → ℝ) := {v | ∀ i, t < v i ↔ i ∈ T}

theorem measurableSet_exactly (T : Finset (Fin n)) (t : ℝ) : MeasurableSet (exactly T t) := by
  have : exactly T t = ⋂ i, {v | t < v i ↔ i ∈ T} := by ext v; simp [exactly]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : i ∈ T
  · simp only [h, iff_true]; exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · simp only [h, iff_false, not_lt]; exact measurableSet_le (measurable_pi_apply i) measurable_const

theorem integral_cnt_joint (H : Measure (Fin n → ℝ)) [IsProbabilityMeasure H] (g : ℕ → ℝ) (t : ℝ) :
    ∫ v, g (cnt (Ioi t) v) ∂H = ∑ T : Finset (Fin n), H.real (exactly T t) * g #T := by
  classical
  have e1 : ∀ v : Fin n → ℝ, g (cnt (Ioi t) v) =
      ∑ T : Finset (Fin n), (exactly T t).indicator (fun _ => g #T) v := by
    intro v
    rw [Finset.sum_eq_single (Finset.univ.filter fun i => t < v i)]
    · rw [Set.indicator_of_mem (by intro i; simp)]
      unfold cnt; congr
    · intro T _ hne
      refine Set.indicator_of_notMem (fun h => hne ?_) _
      ext i; simp [h i]
    · simp
  simp_rw [e1]
  rw [integral_finset_sum _ fun T _ => (integrable_const _).indicator (measurableSet_exactly T t)]
  exact Finset.sum_congr rfl fun T _ => by
    rw [integral_indicator_const _ (measurableSet_exactly T t), smul_eq_mul]

/-- The first `j` buyers. -/
def firstBuyers (n j : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < j

theorem mem_firstBuyers {j : ℕ} {i : Fin n} : i ∈ firstBuyers n j ↔ i.val < j := by
  simp [firstBuyers]

theorem card_firstBuyers {j : ℕ} (hj : j ≤ n) : #(firstBuyers n j) = j := by
  have : firstBuyers n j = (Finset.univ : Finset (Fin j)).map (Fin.castLEEmb hj) := by
    ext i
    simp only [mem_firstBuyers, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨⟨i, h⟩, by ext; simp⟩, by rintro ⟨x, rfl⟩; simp⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Under exchangeability only the number of buyers with high values matters. -/
theorem Exchangeable.exactly_eq {H : Measure (Fin n → ℝ)} (hH : Exchangeable H)
    {T T' : Finset (Fin n)} (h : #T = #T') (t : ℝ) : H (exactly T t) = H (exactly T' t) := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ T' ↔ i ∈ T := by
    have e : {x // x ∈ T} ≃ {x // x ∈ T'} := Finset.equivOfCardEq h
    refine ⟨e.extendSubtype, fun i => ?_⟩
    by_cases hi : i ∈ T
    · exact ⟨fun _ => hi, fun _ => e.extendSubtype_mem i hi⟩
    · exact ⟨fun h => absurd h (e.extendSubtype_not_mem i hi), fun h => absurd h hi⟩
  have hm : Measurable fun (v : Fin n → ℝ) i => v (σ i) := by fun_prop
  have hpre : (fun (v : Fin n → ℝ) i => v (σ i)) ⁻¹' exactly T t = exactly T' t := by
    ext v
    simp only [exactly, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · intro h i
      have := h (σ.symm i)
      rw [Equiv.apply_symm_apply, ← hσ, Equiv.apply_symm_apply] at this; exact this
    · intro h i; rw [h, hσ]
  conv_lhs => rw [← hH σ, Measure.map_apply hm (measurableSet_exactly T t), hpre]

/-- Affiliation and exchangeability make `w_j=P(exactly the first j values exceed t)` log-convex. -/
theorem logConvex_of_affiliated {H : Measure (Fin n → ℝ)} [IsProbabilityMeasure H]
    (hE : Exchangeable H) (hA : Affiliated H) (t : ℝ) {j : ℕ} (hj : j + 2 ≤ n) :
    H.real (exactly (firstBuyers n (j + 1)) t) ^ 2 ≤
      H.real (exactly (firstBuyers n j) t) * H.real (exactly (firstBuyers n (j + 2)) t) := by
  classical
  set i₀ : Fin n := ⟨j, by omega⟩
  set i₁ : Fin n := ⟨j + 1, by omega⟩
  set S : Set (Fin n → ℝ) := {v | ∀ i : Fin n, (i.val < j → t < v i) ∧ (j + 1 < i.val → v i ≤ t)}
  set A : Set (Fin n → ℝ) := {v | t < v i₀}
  set B : Set (Fin n → ℝ) := {v | t < v i₁}
  set T' : Finset (Fin n) := insert i₁ (firstBuyers n j)
  have hSm : MeasurableSet S := by
    have : S = ⋂ i : Fin n, {v | (i.val < j → t < v i) ∧ (j + 1 < i.val → v i ≤ t)} := by
      ext v; simp [S]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
    · by_cases h : i.val < j
      · simp only [h, true_implies]; exact measurableSet_lt measurable_const (measurable_pi_apply i)
      · simp only [h, false_implies]; exact MeasurableSet.const True
    · by_cases h : j + 1 < i.val
      · simp only [h, true_implies]; exact measurableSet_le (measurable_pi_apply i) measurable_const
      · simp only [h, false_implies]; exact MeasurableSet.const True
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (measurable_pi_apply i₀)
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply i₁)
  have hSl : IsSublattice S := by
    refine ⟨fun v hv w hw i => ⟨fun h => ?_, fun h => ?_⟩, fun v hv w hw i => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact lt_sup_of_lt_left ((hv i).1 h)
    · exact sup_le ((hv i).2 h) ((hw i).2 h)
    · exact lt_inf_iff.2 ⟨(hv i).1 h, (hw i).1 h⟩
    · exact inf_le_of_left_le ((hv i).2 h)
  have hAu : IsUpperSet A := fun v w hvw hv => lt_of_lt_of_le hv (hvw i₀)
  have hBu : IsUpperSet B := fun v w hvw hv => lt_of_lt_of_le hv (hvw i₁)
  have hv0 : i₀.val = j := rfl
  have hv1 : i₁.val = j + 1 := rfl
  have split : ∀ i : Fin n, i.val < j ∨ i = i₀ ∨ i = i₁ ∨ j + 1 < i.val := by
    intro i
    rcases lt_or_ge i.val j with h | h
    · exact Or.inl h
    rcases h.eq_or_lt with h | h
    · exact Or.inr (Or.inl (Fin.ext h.symm))
    rcases (Nat.succ_le_of_lt h).eq_or_lt with h | h
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h.symm)))
    · exact Or.inr (Or.inr (Or.inr h))
  -- the four cells of `S`
  have cell : ∀ (T : Finset (Fin n)), (∀ i : Fin n, i.val < j → i ∈ T) →
      (∀ i : Fin n, j + 1 < i.val → i ∉ T) → ∀ v,
        v ∈ exactly T t ↔ v ∈ S ∧ (t < v i₀ ↔ i₀ ∈ T) ∧ (t < v i₁ ↔ i₁ ∈ T) := by
    intro T h1 h2 v
    constructor
    · intro h
      exact ⟨fun i => ⟨fun hi => (h i).2 (h1 i hi), fun hi => not_lt.1 fun hc => h2 i hi ((h i).1 hc)⟩,
        h i₀, h i₁⟩
    · rintro ⟨h, h3, h4⟩ i
      rcases split i with hi | rfl | rfl | hi
      · exact ⟨fun _ => h1 i hi, fun _ => (h i).1 hi⟩
      · exact h3
      · exact h4
      · exact ⟨fun hc => absurd hc (not_lt.2 ((h i).2 hi)), fun hc => absurd hc (h2 i hi)⟩
  have c0 := cell (firstBuyers n j) (fun i hi => mem_firstBuyers.2 hi)
    (fun i hi h => by have := mem_firstBuyers.1 h; omega)
  have c1 := cell (firstBuyers n (j + 1)) (fun i hi => mem_firstBuyers.2 (by omega))
    (fun i hi h => by have := mem_firstBuyers.1 h; omega)
  have c2 := cell (firstBuyers n (j + 2)) (fun i hi => mem_firstBuyers.2 (by omega))
    (fun i hi h => by have := mem_firstBuyers.1 h; omega)
  have hne : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; omega
  have c1' := cell T' (fun i hi => Finset.mem_insert_of_mem (mem_firstBuyers.2 hi)) (fun i hi h => by
    rcases Finset.mem_insert.1 h with rfl | h
    · omega
    · have := mem_firstBuyers.1 h; omega)
  have m : ∀ (i : Fin n) l, i ∈ firstBuyers n l ↔ i.val < l := fun i l => mem_firstBuyers
  have m0' : i₀ ∈ T' ↔ False := by simp [T', hne, m, hv0]
  have m1' : i₁ ∈ T' ↔ True := by simp [T']
  simp only [m, hv0, hv1, m0', m1'] at c0 c1 c2 c1'
  have eAB : A ∩ B ∩ S = exactly (firstBuyers n (j + 2)) t := by
    ext v; rw [c2]; simp only [A, B, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, by simp [h1], by simp [h2]⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2.2 (by omega), h3.2 (by omega)⟩, h1⟩
  have eA : A ∩ S = exactly (firstBuyers n (j + 1)) t ∪ exactly (firstBuyers n (j + 2)) t := by
    ext v; rw [Set.mem_union, c1, c2]; simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq]
    by_cases h1 : t < v i₀ <;> by_cases h2 : t < v i₁ <;> simp [h1, h2]
  have eB : B ∩ S = exactly T' t ∪ exactly (firstBuyers n (j + 2)) t := by
    ext v; rw [Set.mem_union, c1', c2]; simp only [B, Set.mem_inter_iff, Set.mem_setOf_eq]
    by_cases h1 : t < v i₀ <;> by_cases h2 : t < v i₁ <;> simp [h1, h2]
  have eS : S = (exactly (firstBuyers n j) t ∪ exactly (firstBuyers n (j + 1)) t) ∪
      (exactly T' t ∪ exactly (firstBuyers n (j + 2)) t) := by
    ext v; simp only [Set.mem_union]; rw [c0, c1, c1', c2]
    by_cases h1 : t < v i₀ <;> by_cases h2 : t < v i₁ <;> simp [h1, h2]
  have dis : ∀ {T T'' : Finset (Fin n)}, T ≠ T'' → Disjoint (exactly T t) (exactly T'' t) := by
    intro T T'' h
    rw [Set.disjoint_left]
    intro v h1 h2
    exact h (Finset.ext fun i => (h1 i).symm.trans (h2 i))
  have hc := card_firstBuyers (n := n) (j := j) (by omega)
  have hc1 := card_firstBuyers (n := n) (j := j + 1) (by omega)
  have hc2 := card_firstBuyers (n := n) (j := j + 2) hj
  have hcT : #T' = j + 1 := by
    rw [Finset.card_insert_of_notMem (by rw [m]; omega), hc]
  have ne : ∀ {T T'' : Finset (Fin n)}, #T ≠ #T'' → T ≠ T'' := fun h h' => h (by rw [h'])
  have hneT : firstBuyers n (j + 1) ≠ T' := fun h => by
    have h1 : i₀ ∈ firstBuyers n (j + 1) := by rw [m]; omega
    rw [h] at h1; exact m0'.1 h1
  set w0 := H.real (exactly (firstBuyers n j) t)
  set w1 := H.real (exactly (firstBuyers n (j + 1)) t) with hw1
  set w2 := H.real (exactly (firstBuyers n (j + 2)) t)
  have hT : H.real (exactly T' t) = w1 := by
    rw [hw1, measureReal_def, measureReal_def, hE.exactly_eq (hcT.trans hc1.symm)]
  have rA : H.real (A ∩ S) = w1 + w2 := by
    rw [eA, measureReal_union (dis (ne (by omega))) (measurableSet_exactly _ _)]
  have rB : H.real (B ∩ S) = w1 + w2 := by
    rw [eB, measureReal_union (dis (ne (by omega))) (measurableSet_exactly _ _), hT]
  have rS : H.real S = w0 + w1 + (w1 + w2) := by
    rw [eS, measureReal_union _ ((measurableSet_exactly _ _).union (measurableSet_exactly _ _)),
      measureReal_union (dis (ne (by omega))) (measurableSet_exactly _ _),
      measureReal_union (dis (ne (by omega))) (measurableSet_exactly _ _), hT]
    refine Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨dis (ne (by omega)), dis (ne (by omega))⟩,
      Set.disjoint_union_right.2 ⟨dis hneT, dis (ne (by omega))⟩⟩
  have key := hA S A B hSm hAm hBm hSl hAu hBu
  have key' : H.real (A ∩ S) * H.real (B ∩ S) ≤ H.real (A ∩ B ∩ S) * H.real S := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) key
  rw [rA, rB, rS, eAB] at key'
  nlinarith

/-! ### Equation (A-10) -/

/-- **Equation (A-10).** If `q₀` maximizes the binomial expectation `ℓ_t` on `[0,1]` and is
interior, no positively dependent law gives a larger expected loss at this price level. -/
theorem dep_level {H : Measure (Fin n → ℝ)} [IsProbabilityMeasure H] (hH : PositivelyDependent H)
    {φ : ℕ → ℝ} {q₀ : ℝ} (h0 : 0 < q₀) (h1 : q₀ < 1)
    (hmax : ∀ z ∈ Set.Icc (0 : ℝ) 1, binE n φ z ≤ binE n φ q₀)
    (hφ : ∀ c i j l, i ≤ j → j ≤ l → l ≤ n → c < φ i → c < φ l → c < φ j) :
    ∫ v, φ (cnt (Ioi t) v) ∂H ≤ binE n φ q₀ := by
  rcases hH with ⟨hE, hA⟩ | ⟨Ω, _, ν, κ, _, _, rfl⟩
  · have key : ∀ g : ℕ → ℝ, ∫ v, g (cnt (Ioi t) v) ∂H =
        ∑ j ∈ range (n + 1), (n.choose j : ℝ) * H.real (exactly (firstBuyers n j) t) * g j := by
      intro g
      rw [integral_cnt_joint]
      have : ∀ T : Finset (Fin n), H.real (exactly T t) * g #T =
          (fun j => H.real (exactly (firstBuyers n j) t) * g j) #T := fun T => by
        have hc : #T ≤ n := by simpa using Finset.card_le_univ T
        simp only [measureReal_def]
        rw [hE.exactly_eq (card_firstBuyers hc).symm]
      rw [Finset.sum_congr rfl fun T _ => this T, ← Finset.powerset_univ,
        Finset.sum_powerset_apply_card (fun j => H.real (exactly (firstBuyers n j) t) * g j)]
      simp [nsmul_eq_mul, mul_assoc]
    rw [key]
    refine level_bound h0 h1 hmax hφ (fun j => measureReal_nonneg)
      (fun j hj => logConvex_of_affiliated hE hA t hj) ?_
    have := key fun _ => 1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    exact this.symm
  · have hm := measurable_iid_kernel (n := n) κ
    haveI hpr : IsProbabilityMeasure (ν.bind fun ω => iid n (κ ω)) := ‹_›
    have hreal : ∀ E : Set (Fin n → ℝ), MeasurableSet E →
        Integrable (fun ω => (iid n (κ ω)).real E) ν ∧
        (ν.bind fun ω => iid n (κ ω)).real E = ∫ ω, (iid n (κ ω)).real E ∂ν := by
      intro E hE
      have hmE : Measurable fun ω => iid n (κ ω) E := (Measure.measurable_coe hE).comp hm
      refine ⟨Integrable.of_bound (C := 1) hmE.ennreal_toReal.aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_), ?_⟩
      · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
      · simp only [measureReal_def]
        rw [Measure.bind_apply hE hm.aemeasurable, integral_toReal hmE.aemeasurable
          (Eventually.of_forall fun ω => measure_lt_top _ _)]
    rw [integral_cnt_joint]
    have e : ∑ T : Finset (Fin n), (ν.bind fun ω => iid n (κ ω)).real (exactly T t) * φ #T =
        ∫ ω, binE n φ (tail (κ ω) t) ∂ν := by
      have h2 : ∀ ω, binE n φ (tail (κ ω) t) =
          ∑ T : Finset (Fin n), (iid n (κ ω)).real (exactly T t) * φ #T := fun ω => by
        rw [← integral_cnt_joint]; exact (integral_cnt (κ ω) measurableSet_Ioi φ).symm
      simp_rw [h2]
      rw [integral_finset_sum _ fun T _ => (hreal _ (measurableSet_exactly T t)).1.mul_const _]
      exact Finset.sum_congr rfl fun T _ => by
        rw [(hreal _ (measurableSet_exactly T t)).2, integral_mul_const]
    have hi : Integrable (fun ω => binE n φ (tail (κ ω) t)) ν := by
      obtain ⟨B, hB0, hB⟩ := exists_bound (continuous_binE n φ)
      refine Integrable.of_bound (C := B) ?_ (Eventually.of_forall fun ω => hB _ (tail_mem (κ ω) t))
      exact ((continuous_binE n φ).measurable.comp
        (Kernel.measurable_coe κ measurableSet_Ioi).ennreal_toReal).aestronglyMeasurable
    rw [e]
    calc _ ≤ ∫ _ω, binE n φ q₀ ∂ν :=
          integral_mono hi (integrable_const _) fun ω => hmax _ (tail_mem (κ ω) t)
      _ = _ := by simp

end RMUA
