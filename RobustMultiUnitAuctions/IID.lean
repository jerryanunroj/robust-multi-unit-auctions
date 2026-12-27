import RobustMultiUnitAuctions.Binomial
import RobustMultiUnitAuctions.OrderStat

/-!
# Independent draws: binomial counts and one-coordinate resampling
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F]

/-- The law `F^{⊗n}` of a profile of i.i.d. values. -/
noncomputable abbrev iid (n : ℕ) (F : Measure ℝ) : Measure (Fin n → ℝ) := Measure.pi fun _ => F

open scoped Classical in
/-- Number of coordinates in `U` whose value lies in `S`. -/
noncomputable def cntOn (U : Finset (Fin n)) (S : Set ℝ) (v : Fin n → ℝ) : ℕ :=
  #{i ∈ U | v i ∈ S}

theorem cntOn_univ (S : Set ℝ) (v : Fin n → ℝ) : cntOn Finset.univ S v = cnt S v := rfl

theorem cntOn_le (U : Finset (Fin n)) (S : Set ℝ) (v : Fin n → ℝ) : cntOn U S v ≤ #U := by
  classical
  exact card_filter_le _ _

/-- The number of successes in the coordinates `U` is binomial. -/
theorem integral_cntOn (U : Finset (Fin n)) {S : Set ℝ} (hS : MeasurableSet S) (g : ℕ → ℝ) :
    ∫ v, g (cntOn U S v) ∂(iid n F) = binE #U g (F.real S) := by
  classical
  -- the event that exactly the coordinates in `T ⊆ U` succeed
  let E : Finset (Fin n) → Set (Fin n → ℝ) := fun T =>
    Set.univ.pi fun i => if i ∈ U then (if i ∈ T then S else Sᶜ) else Set.univ
  have hE : ∀ T, MeasurableSet (E T) := fun T =>
    MeasurableSet.univ_pi fun i => by split_ifs <;> simp [hS]
  have hmem : ∀ v, ∀ T ∈ U.powerset, v ∈ E T ↔ T = U.filter (fun i => v i ∈ S) := by
    intro v T hT
    rw [Finset.mem_powerset] at hT
    simp only [E, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h; ext i
      have := h i
      by_cases hi : i ∈ U
      · by_cases hiT : i ∈ T <;> simp_all
      · simp only [Finset.mem_filter, hi, false_and, iff_false]; exact fun h => hi (hT h)
    · rintro rfl i
      by_cases hi : i ∈ U <;> by_cases hiT : v i ∈ S <;> simp [hi, hiT]
  have e1 : ∀ v, g (cntOn U S v) = ∑ T ∈ U.powerset, (E T).indicator (fun _ => g #T) v := by
    intro v
    rw [Finset.sum_eq_single (U.filter (fun i => v i ∈ S))]
    · rw [Set.indicator_of_mem ((hmem v _ (by simp)).2 rfl)]; rfl
    · intro T hT hne
      rw [Set.indicator_of_notMem]
      rwa [hmem v T hT]
    · intro h; simp at h
  have e2 : ∀ T ∈ U.powerset, (iid n F).real (E T) =
      F.real S ^ #T * (1 - F.real S) ^ (#U - #T) := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have : ∀ i, (F (if i ∈ U then (if i ∈ T then S else Sᶜ) else Set.univ)).toReal =
        (if i ∈ T then F.real S else 1) * (if i ∈ U \ T then 1 - F.real S else 1) := by
      intro i
      by_cases hi : i ∈ U
      · by_cases hiT : i ∈ T
        · simp [hi, hiT, measureReal_def]
        · simp [hi, hiT, ← measureReal_def, probReal_compl_eq_one_sub hS]
      · have : i ∉ T := fun h => hi (hT h)
        simp [hi, this]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp [card_sdiff_of_subset hT]
  simp_rw [e1]
  rw [integral_finset_sum _ fun T _ => (integrable_const _).indicator (hE T)]
  have e3 : ∀ T ∈ U.powerset, ∫ v, (E T).indicator (fun _ => g #T) v ∂(iid n F) =
      F.real S ^ #T * (1 - F.real S) ^ (#U - #T) * g #T := by
    intro T hT
    rw [integral_indicator_const _ (hE T), e2 T hT, smul_eq_mul]
  rw [Finset.sum_congr rfl e3, Finset.sum_powerset_apply_card
    (fun m => F.real S ^ m * (1 - F.real S) ^ (#U - m) * g m)]
  unfold binE binP
  exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul]; ring

theorem integral_cnt {S : Set ℝ} (hS : MeasurableSet S) (g : ℕ → ℝ) :
    ∫ v, g (cnt S v) ∂(iid n F) = binE n g (F.real S) := by
  have := integral_cntOn F (Finset.univ : Finset (Fin n)) hS g
  simpa [cntOn_univ] using this

/-- Resampling coordinate `i` independently leaves the i.i.d. law unchanged. -/
theorem measurePreserving_update (i : Fin n) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1)
      (F.prod (iid n F)) (iid n F) := by
  classical
  have hm : Measurable fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1 := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j = i
    · subst h; simpa using measurable_fst
    · simp only [Function.update_of_ne h]; fun_prop
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1) ⁻¹' (Set.univ.pi s) =
      (s i) ×ˢ (Set.univ.pi (Function.update s i Set.univ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · simpa [Function.update_of_ne hj] using h2 j
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ) (fun j => F (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem integral_update {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (iid n F)) (i : Fin n) :
    ∫ v, f v ∂(iid n F) = ∫ v, ∫ t, f (Function.update v i t) ∂F ∂(iid n F) := by
  have mp := measurePreserving_update F i
  have hi : Integrable (fun z : ℝ × (Fin n → ℝ) => f (Function.update z.2 i z.1))
      (F.prod (iid n F)) := mp.integrable_comp_of_integrable hf
  have h1 : ∫ v, f v ∂(iid n F) =
      ∫ z, f (Function.update z.2 i z.1) ∂(F.prod (iid n F)) := by
    conv_lhs => rw [← mp.map_eq]
    exact integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact hf.aestronglyMeasurable)
  rw [h1, integral_prod_symm _ hi]

end RMUA
