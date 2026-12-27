import RobustMultiUnitAuctions.Envelope

/-!
# Averaging a mechanism over the names of the buyers

Values are i.i.d., so averaging a mechanism over all permutations of the buyers changes no expected
revenue. The averaged mechanism is still DSIC, IR, feasible, and standard if the original one is. This is
used only in the proof of the lower bound for standard mechanisms (Lemma 4). The class `𝓜` itself contains
all asymmetric mechanisms.
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a b : ℝ}

theorem measurePreserving_perm (F : Measure ℝ) [IsProbabilityMeasure F] (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun v : Fin n → ℝ => v ∘ π) (iid n F) (iid n F) := by
  have hm : Measurable fun v : Fin n → ℝ => v ∘ π :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun v : Fin n → ℝ => v ∘ π) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => s (π.symm i) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => by simpa using h (π i)⟩
  rw [this, Measure.pi_pi]
  exact Equiv.prod_comp π.symm fun i => F (s i)

theorem integral_perm (F : Measure ℝ) [IsProbabilityMeasure F] (π : Equiv.Perm (Fin n))
    (f : (Fin n → ℝ) → ℝ) : ∫ v, f (v ∘ π) ∂(iid n F) = ∫ v, f v ∂(iid n F) := by
  have e : MeasurableEmbedding fun v : Fin n → ℝ => v ∘ π := by
    have := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π.symm).measurableEmbedding
    convert this using 1
    ext v i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) π.symm v (π i)
    simp only [Equiv.symm_apply_apply] at this
    exact this.symm
  exact (measurePreserving_perm F π).integral_comp e f

theorem cnt_perm (S : Set ℝ) (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : cnt S (v ∘ π) = cnt S v := by
  classical
  unfold cnt
  refine Finset.card_bij (fun i _ => π i) (fun i hi => ?_) (fun i _ j _ h => π.injective h) fun j hj => ?_
  · simpa using hi
  · exact ⟨π.symm j, by simpa using hj, by simp⟩

theorem ordStat_perm (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) :
    ordStat (v ∘ π) j = ordStat v j := by
  refine eq_of_forall_lt_iff fun t => ?_
  rw [lt_ordStat_iff _ h1 hj, lt_ordStat_iff _ h1 hj, cnt_perm]

theorem box_perm {v : Fin n → ℝ} (hv : v ∈ box n a b) (π : Equiv.Perm (Fin n)) : v ∘ π ∈ box n a b :=
  fun i => hv (π i)

theorem update_perm (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) (z : ℝ) :
    Function.update v i z ∘ π = Function.update (v ∘ π) (π.symm i) z := by
  ext j
  by_cases h : j = π.symm i
  · subst h; rw [Function.comp_apply, Equiv.apply_symm_apply, Function.update_self, Function.update_self]
  · have : π j ≠ i := fun h2 => h (by rw [← h2]; simp)
    simp [Function.update_of_ne h, Function.update_of_ne this]

namespace Mechanism
variable (M : Mechanism n k a b)

/-- The average of `M` over all assignments of names to buyers. -/
noncomputable def symm : Mechanism n k a b where
  x v i := (∑ π : Equiv.Perm (Fin n), M.x (v ∘ π) (π.symm i)) / (n.factorial : ℝ)
  p v i := (∑ π : Equiv.Perm (Fin n), M.p (v ∘ π) (π.symm i)) / (n.factorial : ℝ)
  meas_x i := by
    refine (Finset.measurable_sum _ fun π _ => ?_).div_const _
    exact (M.meas_x (π.symm i)).comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  meas_p i := by
    refine (Finset.measurable_sum _ fun π _ => ?_).div_const _
    exact (M.meas_p (π.symm i)).comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  x_nonneg v hv i := div_nonneg (Finset.sum_nonneg fun π _ => M.x_nonneg _ (box_perm hv π) _) (by positivity)
  x_le_one v hv i := by
    rw [div_le_one (by positivity)]
    calc _ ≤ ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) :=
          Finset.sum_le_sum fun π _ => M.x_le_one _ (box_perm hv π) _
      _ = _ := by simp [Fintype.card_perm]
  feasible v hv := by
    rw [← Finset.sum_div, div_le_iff₀ (by positivity), Finset.sum_comm]
    calc _ ≤ ∑ _π : Equiv.Perm (Fin n), (k : ℝ) := Finset.sum_le_sum fun π _ => by
          rw [Equiv.sum_comp π.symm fun i => M.x (v ∘ π) i]; exact M.feasible _ (box_perm hv π)
      _ = _ := by simp [Fintype.card_perm]; ring
  ic v hv i z hz := by
    rw [mul_div_assoc', mul_div_assoc', ← sub_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [update_perm]
    have := M.ic _ (box_perm hv π) (π.symm i) z hz
    simpa using this
  ir v hv i := by
    rw [mul_div_assoc', ← sub_div]
    refine div_nonneg ?_ (by positivity)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun π _ => ?_
    have := M.ir _ (box_perm hv π) (π.symm i)
    simpa using this

/-- Relabeling the buyers relabels the allocation. -/
theorem symm_x_perm (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    M.symm.x (v ∘ σ) i = M.symm.x v (σ i) := by
  simp only [symm]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
  have e1 : (v ∘ σ) ∘ π = v ∘ (σ * π) := by ext j; simp
  have e2 : (σ * π).symm (σ i) = π.symm i := by
    rw [Equiv.symm_apply_eq]; simp
  simp only [Equiv.coe_mulLeft, e1, e2]

theorem symm_isStandard (hk : 1 ≤ k) (hkn : k ≤ n) (h : M.IsStandard) : M.symm.IsStandard := by
  intro v hv i hi
  simp only [symm]
  rw [Finset.sum_eq_zero, zero_div]
  intro π _
  refine h _ (box_perm hv π) _ ?_
  rw [ordStat_perm v π hk hkn]; simpa using hi

/-- Averaging over names changes no expected revenue. -/
theorem revR_le_symm (hab : a ≤ b) (ha : 0 ≤ a) {F : Measure ℝ} (hF : IsLaw a b F) :
    M.revR hab F ≤ (M.normalize hab).symm.revR hab F := by
  haveI := hF.prob
  set N := M.normalize hab
  have hi : Integrable (fun v => ∑ i, N.p v i) (iid n F) :=
    integrable_finset_sum _ fun i _ => M.integrable_normalize_p hab ha hF i
  have e : ∀ v, ∑ i, N.symm.p v i =
      (∑ π : Equiv.Perm (Fin n), ∑ i, N.p (v ∘ π) i) / (n.factorial : ℝ) := by
    intro v
    simp only [symm]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun π _ => Equiv.sum_comp π.symm fun i => N.p (v ∘ π) i
  have hπ : ∀ π : Equiv.Perm (Fin n), Integrable (fun v => ∑ i, N.p (v ∘ π) i) (iid n F) := fun π =>
    (measurePreserving_perm F π).integrable_comp_of_integrable hi
  have h1 : Integrable (fun v => ∑ i, N.symm.p v i) (iid n F) := by
    simp_rw [e]; exact (integrable_finset_sum _ fun π _ => hπ π).div_const _
  have h2 : ∫ v, ∑ i, N.symm.p v i ∂(iid n F) = M.revR hab F := by
    simp_rw [e]
    rw [integral_div, integral_finset_sum _ fun π _ => hπ π]
    have : ∀ π : Equiv.Perm (Fin n), ∫ v, ∑ i, N.p (v ∘ π) i ∂(iid n F) = M.revR hab F := fun π =>
      integral_perm F π fun v => ∑ i, N.p v i
    simp_rw [this]
    simp [Fintype.card_perm]
    field_simp
  have h3 := N.symm.Rev_le hab ha hF
  unfold Rev at h3
  rw [eexp_of_integrable h1, h2, EReal.coe_le_coe_iff] at h3
  exact h3

end Mechanism
end RMUA
