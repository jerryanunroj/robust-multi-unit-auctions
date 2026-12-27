import RobustMultiUnitAuctions.Symmetrize
import RobustMultiUnitAuctions.StdGap

/-!
# Mixtures of a high and a low law, and the revenue of standard mechanisms against them

`noise p H W` draws from `H` with probability `p` and from `W` otherwise. In the proof of Lemma 4, `H` is
the high component of `F_{p,s}` and `W` is uniform on many points just above the floor.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a b lam p s c : ℝ}

/-- Draw from `H` with probability `p` and from `W` with probability `1-p`. -/
noncomputable def noise (p : ℝ) (H W : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal p • H + ENNReal.ofReal (1 - p) • W

/-- The indicator (one or zero) of a high draw. -/
noncomputable def coin (p : ℝ) : Measure ℝ := noise p (Measure.dirac 1) (Measure.dirac 0)

section noise
variable {H W : Measure ℝ} [IsProbabilityMeasure H] [IsProbabilityMeasure W] (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

theorem noise_prob : IsProbabilityMeasure (noise p H W) := ⟨by
  unfold noise
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp0 (by linarith)]
  simp⟩

theorem noise_isLaw (hH : IsLaw a b H) (hW : IsLaw a b W) : IsLaw a b (noise p H W) := by
  refine ⟨noise_prob hp0 hp1, ?_⟩
  unfold noise
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hH.supp, hW.supp]; simp

omit [IsProbabilityMeasure H] [IsProbabilityMeasure W] in
theorem integral_noise {φ : ℝ → ℝ} (h1 : Integrable φ H) (h2 : Integrable φ W) :
    ∫ t, φ t ∂(noise p H W) = p * ∫ t, φ t ∂H + (1 - p) * ∫ t, φ t ∂W := by
  unfold noise
  rw [integral_add_measure (h1.smul_measure (by simp)) (h2.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

theorem noise_real {S : Set ℝ} (hS : MeasurableSet S) :
    (noise p H W).real S = p * H.real S + (1 - p) * W.real S := by
  haveI := noise_prob (H := H) (W := W) hp0 hp1
  have h1 : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ.real S = ∫ t, S.indicator (fun _ => (1 : ℝ)) t ∂μ :=
    fun μ _ => by rw [integral_indicator_const _ hS]; simp
  rw [h1 _ this, h1 H inferInstance, h1 W inferInstance]
  exact integral_noise hp0 hp1 ((integrable_const _).indicator hS) ((integrable_const _).indicator hS)

theorem measurePreserving_noise :
    MeasurePreserving (fun z : ℝ × ℝ × ℝ => if z.1 = 1 then z.2.1 else z.2.2)
      ((coin p).prod (H.prod W)) (noise p H W) := by
  have hm : Measurable fun z : ℝ × ℝ × ℝ => if z.1 = 1 then z.2.1 else z.2.2 :=
    Measurable.ite (measurable_fst (measurableSet_singleton 1)) (by fun_prop) (by fun_prop)
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  haveI : IsProbabilityMeasure (coin p) := noise_prob hp0 hp1
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  unfold coin
  nth_rewrite 1 [noise]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  have e1 : Prod.mk (1 : ℝ) ⁻¹' ((fun z : ℝ × ℝ × ℝ => if z.1 = 1 then z.2.1 else z.2.2) ⁻¹' S) = S ×ˢ Set.univ := by
    ext z; simp
  have e2 : Prod.mk (0 : ℝ) ⁻¹' ((fun z : ℝ × ℝ × ℝ => if z.1 = 1 then z.2.1 else z.2.2) ⁻¹' S) = Set.univ ×ˢ S := by
    ext z; simp
  rw [e1, e2, Measure.prod_prod, Measure.prod_prod]
  unfold noise; simp

/-- Draw the set of high buyers, the high values and the low values independently. -/
theorem integral_iid_noise {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (iid n (noise p H W))) :
    ∫ v, f v ∂(iid n (noise p H W)) =
      ∫ τ, ∫ l, ∫ h, f (fun i => if τ i = 1 then h i else l i) ∂(iid n H) ∂(iid n W) ∂(iid n (coin p)) ∧
    Integrable (fun τ => ∫ l, ∫ h, f (fun i => if τ i = 1 then h i else l i) ∂(iid n H) ∂(iid n W))
      (iid n (coin p)) := by
  haveI : IsProbabilityMeasure (coin p) := noise_prob hp0 hp1
  haveI := noise_prob (H := H) (W := W) hp0 hp1
  have m1 : MeasurePreserving (fun (z : Fin n → ℝ × ℝ × ℝ) i => if (z i).1 = 1 then (z i).2.1 else (z i).2.2)
      (Measure.pi fun _ => (coin p).prod (H.prod W)) (iid n (noise p H W)) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_noise hp0 hp1
  have m2 := (measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin n) (fun _ => coin p)
    (fun _ => H.prod W)).symm
  have m3 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => H) (fun _ => W)).symm
  have m4 := (MeasurePreserving.id (iid n (coin p))).prod m3
  have m5 := m1.comp (m2.comp m4)
  have hi := m5.integrable_comp_of_integrable hf
  have h1 : ∫ v, f v ∂(iid n (noise p H W)) = ∫ z : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      f (fun i => if z.1 i = 1 then z.2.1 i else z.2.2 i) ∂((iid n (coin p)).prod ((iid n H).prod (iid n W))) := by
    conv_lhs => rw [← m5.map_eq]
    rw [integral_map m5.measurable.aemeasurable (by rw [m5.map_eq]; exact hf.aestronglyMeasurable)]
    rfl
  have hi' : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      f (fun i => if z.1 i = 1 then z.2.1 i else z.2.2 i)) ((iid n (coin p)).prod ((iid n H).prod (iid n W))) := hi
  have h2 : ∀ᵐ τ ∂(iid n (coin p)), ∫ y : (Fin n → ℝ) × (Fin n → ℝ),
      f (fun i => if τ i = 1 then y.1 i else y.2 i) ∂((iid n H).prod (iid n W)) =
      ∫ l, ∫ h, f (fun i => if τ i = 1 then h i else l i) ∂(iid n H) ∂(iid n W) := by
    filter_upwards [hi'.prod_right_ae] with τ hτ
    exact integral_prod_symm _ hτ
  refine ⟨?_, hi'.integral_prod_left.congr h2⟩
  rw [h1, integral_prod _ hi']
  exact integral_congr_ae h2

end noise

/-! ### Exchangeability and eligibility -/

/-- Among distinct numbers indexed by `U`, at most `r` have fewer than `r` numbers above them. -/
theorem card_eligible_le (U : Finset (Fin n)) (l : Fin n → ℝ) (hl : Function.Injective l) (r : ℕ) :
    #(U.filter fun i => cntOn U (Ioi (l i)) l < r) ≤ r := by
  classical
  by_contra hcon
  push Not at hcon
  set T := U.filter fun i => cntOn U (Ioi (l i)) l < r
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image l (Finset.card_pos.1 (by omega))
  have h1 : cntOn U (Ioi (l i)) l < r := (Finset.mem_filter.1 hi).2
  have h2 : T.erase i ⊆ U.filter fun j => l j ∈ Ioi (l i) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_erase.1 hj
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj2).1,
      lt_of_le_of_ne (hmin j hj2) fun h => hj1 (hl h).symm⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_erase_of_mem hi] at h3
  have h4 : cntOn U (Ioi (l i)) l = #(U.filter fun j => l j ∈ Ioi (l i)) := by unfold cntOn; congr
  omega

theorem cntOn_perm (U : Finset (Fin n)) (S : Set ℝ) (l : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, π i ∈ U ↔ i ∈ U) : cntOn U S (l ∘ π) = cntOn U S l := by
  classical
  unfold cntOn
  refine Finset.card_bij (fun i _ => π i) (fun i hi => ?_) (fun i _ j _ h => π.injective h) fun j hj => ?_
  · simp only [Finset.mem_filter, Function.comp] at hi ⊢
    exact ⟨(hπ i).2 hi.1, hi.2⟩
  · simp only [Finset.mem_filter] at hj
    exact ⟨π.symm j, by simp only [Finset.mem_filter, Function.comp, Equiv.apply_symm_apply]
                        exact ⟨(hπ _).1 (by simpa using hj.1), hj.2⟩, by simp⟩

theorem measurable_cntOn_Ioi (U : Finset (Fin n)) :
    Measurable fun z : ℝ × (Fin n → ℝ) => cntOn U (Ioi z.1) z.2 := by
  classical
  have : (fun z : ℝ × (Fin n → ℝ) => cntOn U (Ioi z.1) z.2) = fun z => ∑ i ∈ U, if z.1 < z.2 i then 1 else 0 := by
    ext z; unfold cntOn; rw [card_filter]; rfl
  rw [this]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_fst (by fun_prop)) measurable_const measurable_const

theorem measurable_cntOn_self (U : Finset (Fin n)) (i : Fin n) :
    Measurable fun l : Fin n → ℝ => cntOn U (Ioi (l i)) l :=
  (measurable_cntOn_Ioi U).comp (g := fun z : ℝ × (Fin n → ℝ) => cntOn U (Ioi z.1) z.2)
    ((measurable_pi_apply i).prodMk measurable_id : Measurable fun l : Fin n → ℝ => (l i, l))

section draws
variable (W : Measure ℝ) [IsProbabilityMeasure W] {δ : ℝ} (hδ : ∀ x, W.real {x} ≤ δ)
include hδ

/-- The collision probability. -/
theorem prob_collision : (iid n W).real {l | ¬ Function.Injective l} ≤ (n : ℝ) ^ 2 * δ := by
  classical
  have hpair : ∀ i j : Fin n, i ≠ j → (iid n W).real {l | l i = l j} ≤ δ := by
    intro i j hij
    have hS : MeasurableSet {l : Fin n → ℝ | l i = l j} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    have h1 : (iid n W).real {l : Fin n → ℝ | l i = l j} =
        ∫ l, {l : Fin n → ℝ | l i = l j}.indicator (fun _ => (1 : ℝ)) l ∂(iid n W) := by
      rw [integral_indicator_const _ hS]; simp
    rw [h1, integral_update W ((integrable_const _).indicator hS) i]
    have h2 : ∀ l : Fin n → ℝ, ∫ t, {l : Fin n → ℝ | l i = l j}.indicator (fun _ => (1 : ℝ))
        (Function.update l i t) ∂W = W.real {l j} := by
      intro l
      have : (fun t => {l : Fin n → ℝ | l i = l j}.indicator (fun _ => (1 : ℝ)) (Function.update l i t)) =
          ({l j} : Set ℝ).indicator fun _ => 1 := by
        ext t; simp [Set.indicator, Function.update_of_ne hij.symm]
      rw [this, integral_indicator_const _ (measurableSet_singleton _)]; simp
    simp_rw [h2]
    have hm : Measurable fun l : Fin n → ℝ => W.real {l j} := by
      have : (fun l : Fin n → ℝ => W.real {l j}) = fun l => ∫ t, {l : Fin n → ℝ | l i = l j}.indicator
        (fun _ => (1 : ℝ)) (Function.update l i t) ∂W := by ext l; exact (h2 l).symm
      rw [this]
      have hf : Measurable fun z : (Fin n → ℝ) × ℝ => {l : Fin n → ℝ | l i = l j}.indicator
          (fun _ => (1 : ℝ)) (Function.update z.1 i z.2) := by
        refine (measurable_const.indicator hS).comp (measurable_pi_lambda _ fun m => ?_)
        by_cases h : m = i
        · subst h; simpa using measurable_snd
        · simp only [Function.update_of_ne h]; fun_prop
      exact (hf.stronglyMeasurable.integral_prod_right').measurable
    calc _ ≤ ∫ _l, δ ∂(iid n W) := by
          refine integral_mono (Integrable.of_bound (C := 1) hm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun l => ?_)) (integrable_const _) fun l => hδ _
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
      _ = δ := by simp
  have hδ0 : 0 ≤ δ := measureReal_nonneg.trans (hδ 0)
  have hsub : {l : Fin n → ℝ | ¬ Function.Injective l} ⊆
      ⋃ q ∈ (Finset.univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2), {l | l q.1 = l q.2} := by
    intro l hl
    simp only [Set.mem_setOf_eq, Function.Injective] at hl
    push Not at hl
    obtain ⟨i, j, h1, h2⟩ := hl
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨(i, j), by simpa using h2, h1⟩
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ q ∈ (Finset.univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2), (iid n W).real {l | l q.1 = l q.2} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ (Finset.univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2), δ :=
        Finset.sum_le_sum fun q hq => hpair _ _ (Finset.mem_filter.1 hq).2
    _ = #(Finset.univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2) * δ := by simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        have := Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin n)) fun q => q.1 ≠ q.2
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
        rw [sq]; exact_mod_cast this

theorem measurableSet_injective : MeasurableSet {l : Fin n → ℝ | Function.Injective l} := by
  have : {l : Fin n → ℝ | Function.Injective l} = ⋂ i, ⋂ j, {l | l i = l j → i = j} := by
    ext l; simp [Function.Injective]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, imp_false]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- A low buyer competing with the other buyers in `U` for `r` places is eligible with probability at most
`r/#U`, up to collisions. -/
theorem prob_eligible (U : Finset (Fin n)) {i : Fin n} (hi : i ∈ U) (r : ℕ) :
    (iid n W).real {l | cntOn U (Ioi (l i)) l < r} ≤ r / (#U : ℝ) + (n : ℝ) ^ 2 * δ := by
  classical
  have hU : (0 : ℝ) < #U := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
  have hm : ∀ a : Fin n, MeasurableSet {l : Fin n → ℝ | cntOn U (Ioi (l a)) l < r} := fun a =>
    (measurable_cntOn_self U a) (Set.finite_Iio r).measurableSet
  have hsw : ∀ a ∈ U, (iid n W).real {l | cntOn U (Ioi (l a)) l < r} =
      (iid n W).real {l | cntOn U (Ioi (l i)) l < r} := by
    intro a ha
    have mp := measurePreserving_perm W (Equiv.swap i a)
    have := mp.measureReal_preimage (hm i).nullMeasurableSet
    rw [← this]
    congr 1
    ext l
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.comp_apply, Equiv.swap_apply_left]
    rw [cntOn_perm U _ l (Equiv.swap i a) fun b => ?_]
    by_cases h1 : b = i
    · subst h1; simp [ha, hi]
    · by_cases h2 : b = a
      · subst h2; simp [ha, hi]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hind : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      (iid n W).real S = ∫ l, S.indicator (fun _ => (1 : ℝ)) l ∂(iid n W) := fun S hS => by
    rw [integral_indicator_const _ hS]; simp
  have hI := (measurableSet_injective W hδ (n := n)).compl
  have hsum : (#U : ℝ) * (iid n W).real {l | cntOn U (Ioi (l i)) l < r} ≤
      r + #U * (iid n W).real {l | ¬ Function.Injective l} := by
    calc _ = ∑ a ∈ U, (iid n W).real {l | cntOn U (Ioi (l a)) l < r} := by
          rw [Finset.sum_congr rfl hsw]; simp
      _ = ∫ l, ∑ a ∈ U, {l : Fin n → ℝ | cntOn U (Ioi (l a)) l < r}.indicator (fun _ => (1 : ℝ)) l ∂(iid n W) := by
          rw [integral_finset_sum _ fun a _ => (integrable_const _).indicator (hm a)]
          exact Finset.sum_congr rfl fun a _ => hind _ (hm a)
      _ ≤ ∫ l, ((r : ℝ) + #U * {l : Fin n → ℝ | Function.Injective l}ᶜ.indicator (fun _ => (1 : ℝ)) l) ∂(iid n W) := by
          refine integral_mono (integrable_finset_sum _ fun a _ => (integrable_const _).indicator (hm a))
            ((integrable_const _).add (((integrable_const _).indicator hI).const_mul _)) fun l => ?_
          beta_reduce
          have e : ∑ a ∈ U, {l : Fin n → ℝ | cntOn U (Ioi (l a)) l < r}.indicator (fun _ => (1 : ℝ)) l =
              #(U.filter fun a => cntOn U (Ioi (l a)) l < r) := by
            simp only [Set.indicator, Set.mem_setOf_eq]
            rw [← Finset.sum_filter]; simp
          rw [e]
          by_cases hl : Function.Injective l
          · have := card_eligible_le U l hl r
            have h2 : l ∉ {l : Fin n → ℝ | Function.Injective l}ᶜ := fun h => h hl
            rw [Set.indicator_of_notMem h2, mul_zero, add_zero]; exact_mod_cast this
          · have h2 : l ∈ {l : Fin n → ℝ | Function.Injective l}ᶜ := hl
            rw [Set.indicator_of_mem h2, mul_one]
            have : (#(U.filter fun a => cntOn U (Ioi (l a)) l < r) : ℝ) ≤ #U := by
              exact_mod_cast Finset.card_filter_le _ _
            have : (0 : ℝ) ≤ r := by positivity
            linarith
      _ = _ := by
          rw [integral_add (integrable_const _) (((integrable_const _).indicator hI).const_mul _),
            integral_const_mul, ← hind _ hI]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
  have hc := prob_collision (n := n) W hδ
  have h2 := mul_le_mul_of_nonneg_left hc hU.le
  rw [div_add' _ _ _ hU.ne', le_div_iff₀ hU]
  linarith

end draws

end RMUA
