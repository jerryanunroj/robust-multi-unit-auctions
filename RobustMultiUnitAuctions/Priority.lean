import RobustMultiUnitAuctions.Grade

/-!
# Selling to a known distribution (Appendix D.4)

Buyers are ranked by bid and an independent mark. Each buyer faces an extra reserve that depends on the
rivals' reports and marks through the quantile of the `k`th highest rival.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b y q : ℝ}

/-- Grade of the `k`th highest rival of buyer `i`. -/
noncomputable def Yr (k : ℕ) (g : Fin n → ℝ) (i : Fin n) : ℝ := ordStat (Function.update g i 0) k

/-- Grades of a profile. -/
noncomputable def gradeV (F : Measure ℝ) (v U : Fin n → ℝ) : Fin n → ℝ := fun j => grade F (v j) (U j)

open scoped Classical in
/-- Rivals ranked weakly above buyer `i` by bid and mark. -/
noncomputable def above (U v : Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => v i < v j ∨ (v j = v i ∧ j ≠ i ∧ U i ≤ U j)

/-- The winning rule: rank among the first `k` and meet the reserve. -/
def priWins (F : Measure ℝ) (ρ : ℝ → ℝ) (k : ℕ) (U v : Fin n → ℝ) (i : Fin n) : Prop :=
  #(above U v i) < k ∧ ρ (1 - Yr k (gradeV F v U) i) ≤ v i

theorem Yr_update (g : Fin n → ℝ) (i : Fin n) (t : ℝ) : Yr k (Function.update g i t) i = Yr k g i := by
  unfold Yr; rw [Function.update_idem]

theorem gradeV_update (F : Measure ℝ) (v U : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    gradeV F (Function.update v i t) U = Function.update (gradeV F v U) i (grade F t (U i)) := by
  ext j; unfold gradeV
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem Yr_gradeV_update (F : Measure ℝ) (v U : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Yr k (gradeV F (Function.update v i t) U) i = Yr k (gradeV F v U) i := by
  rw [gradeV_update, Yr_update]

variable {F : Measure ℝ} {ρ : ℝ → ℝ}

theorem monoRule_pri (U : Fin n → ℝ) : MonoRule a b (priWins F ρ k U) := by
  classical
  intro v i s _ t _ hst hw
  unfold priWins at hw ⊢
  rw [Yr_gradeV_update] at hw ⊢
  refine ⟨lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_) hw.1, ?_⟩
  · unfold above at hj ⊢
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Function.update_self] at hj ⊢
    by_cases hji : j = i
    · subst hji; rcases hj.2 with h | h
      · simp at h
      · exact absurd rfl h.2.1
    rw [Function.update_of_ne hji] at hj ⊢
    rcases hj.2 with h | h
    · exact Or.inl (hst.trans_lt h)
    · rcases eq_or_lt_of_le hst with h2 | h2
      · exact Or.inr ⟨h.1.trans h2.symm, h.2⟩
      · exact Or.inl (h2.trans_eq h.1.symm)
  · have := hw.2; simp only [Function.update_self] at this ⊢; exact this.trans hst

theorem pri_cap (U v : Fin n → ℝ) : {i | priWins F ρ k U v i}.ncard ≤ k := by
  classical
  set S := {i | priWins F ρ k U v i}
  rw [Set.ncard_eq_toFinset_card' S]
  rcases S.toFinset.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S.toFinset (fun j => toLex (v j, U j)) h
  have hsub : S.toFinset.erase i ⊆ above U v i := fun j hj => by
    rw [Finset.mem_erase] at hj
    have h1 := hmin j hj.2
    rw [Prod.Lex.toLex_le_toLex] at h1
    unfold above
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.1.symm, hj.1, h1.2⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hi] at h2
  have h3 : priWins F ρ k U v i := by simpa [S] using hi
  have := h3.1
  omega

theorem pri_not_low (hk : 1 ≤ k) (hkn : k ≤ n) (U : Fin n → ℝ) {v : Fin n → ℝ} {i : Fin n}
    (hi : v i < ordStat v k) : ¬ priWins F ρ k U v i := by
  classical
  rw [lt_ordStat_iff _ hk hkn] at hi
  intro h
  refine absurd h.1 (not_lt.2 (hi.trans ?_))
  unfold cnt above
  refine Finset.card_le_card fun j hj => ?_
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨Finset.mem_univ _, Or.inl hj.2⟩

section meas
variable [IsProbabilityMeasure F]

theorem measurable_gradeV : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => gradeV F z.2 z.1 := by
  refine measurable_pi_lambda _ fun j => ?_
  have h : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.2 j, z.1 j) := by fun_prop
  exact (measurable_grade F).comp h

theorem measurable_Yr (i : Fin n) : Measurable fun g : Fin n → ℝ => Yr k g i := by
  refine (measurable_ordStat k).comp (measurable_pi_lambda _ fun j => ?_)
  by_cases h : j = i
  · subst h; simp
  · simp only [Function.update_of_ne h]; exact measurable_pi_apply j

theorem measurableSet_pri (hρ : Measurable ρ) (i : Fin n) :
    MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) | priWins F ρ k z.1 z.2 i} := by
  classical
  have h1 : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => #(above z.1 z.2 i) := by
    have : (fun z : (Fin n → ℝ) × (Fin n → ℝ) => #(above z.1 z.2 i)) = fun z =>
        ∑ j, if (z.2 i < z.2 j ∨ (z.2 j = z.2 i ∧ j ≠ i ∧ z.1 i ≤ z.1 j)) then 1 else 0 := by
      ext z; unfold above; rw [Finset.card_filter]
    rw [this]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    have m1 : ∀ j : Fin n, Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 j := fun j => by fun_prop
    have m2 : ∀ j : Fin n, Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 j := fun j => by fun_prop
    exact (measurableSet_lt (m2 i) (m2 j)).union
      ((measurableSet_eq_fun (m2 j) (m2 i)).inter ((MeasurableSet.const _).inter
        (measurableSet_le (m1 i) (m1 j))))
  refine (h1 (measurableSet_Iio (a := k))).inter (measurableSet_le ?_
    ((measurable_pi_apply i).comp measurable_snd))
  exact hρ.comp (measurable_const.sub ((measurable_Yr i).comp measurable_gradeV))

/-- The auction that ranks by bid and mark, with reserve `ρ` in the rival quantile. -/
noncomputable def priAuction (n k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hρ : Measurable ρ) : CoinMechanism n k a b :=
  critMech ha hab (iid n u01) (priWins F ρ k) (measurableSet_pri hρ) (fun U v _ => pri_cap U v) monoRule_pri

theorem priAuction_standard (ha : 0 ≤ a) (hab : a ≤ b) (hk : 1 ≤ k) (hkn : k ≤ n) (hρ : Measurable ρ) :
    (priAuction n k ha hab F hρ).toMechanism ∈ standard n k a b := by
  intro v _ i hi
  change (iid n u01).real {U | priWins F ρ k U v i} = 0
  have : {U : Fin n → ℝ | priWins F ρ k U v i} = ∅ := by
    ext U; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact pri_not_low hk hkn U hi
  rw [this]; simp

theorem pri_expost (ha : 0 ≤ a) (hab : a ≤ b) (hρ : Measurable ρ) :
    (priAuction n k ha hab F hρ).ExPostTruthful := critMech_exPostTruthful _ _ _ _ _ _ _

/-- Revenue of the auction as a joint expectation. -/
theorem Rev_pri (ha : 0 ≤ a) (hab : a ≤ b) (hρ : Measurable ρ) :
    (∀ i, Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => critPay a b (priWins F ρ k z.1) z.2 i)
      ((iid n u01).prod (iid n F))) ∧
    Rev (priAuction n k ha hab F hρ).toMechanism F =
      ((∑ i, ∫ z, critPay a b (priWins F ρ k z.1) z.2 i ∂((iid n u01).prod (iid n F)) : ℝ) : EReal) := by
  have hi : ∀ i, Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => critPay a b (priWins F ρ k z.1) z.2 i)
      ((iid n u01).prod (iid n F)) := fun i => by
    refine Integrable.of_bound (C := b)
      (measurable_critPay hab (measurableSet_pri hρ) monoRule_pri i).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have := critPay_mem (W := priWins F ρ k z.1) ha hab z.2 i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  refine ⟨hi, ?_⟩
  unfold Rev
  have h0 : Integrable (fun v => ∑ i, (priAuction n k ha hab F hρ).toMechanism.p v i) (iid n F) :=
    integrable_finset_sum _ fun i _ => (hi i).integral_prod_right
  rw [eexp_of_integrable h0, integral_finset_sum (μ := iid n F) _
    (f := fun i v => (priAuction n k ha hab F hρ).toMechanism.p v i) fun i _ => (hi i).integral_prod_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prod_symm _ (hi i)]; rfl

/-! ### Joint law of the grades -/

theorem gradeV_preserving :
    MeasurePreserving (fun z : (Fin n → ℝ) × (Fin n → ℝ) => gradeV F z.2 z.1)
      ((iid n u01).prod (iid n F)) (iid n u01) := by
  have h1 : MeasurePreserving (Prod.swap : (Fin n → ℝ) × (Fin n → ℝ) → _)
      ((iid n u01).prod (iid n F)) ((iid n F).prod (iid n u01)) := Measure.measurePreserving_swap
  have h2 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => F) (fun _ => u01)).symm
  have h3 := measurePreserving_pi (fun _ : Fin n => F.prod u01) (fun _ => u01)
    (f := fun _ z => grade F z.1 z.2) fun _ => ⟨measurable_grade F, map_grade F⟩
  exact h3.comp (h2.comp h1)

end meas

theorem Yr_mem (hk : 1 ≤ k) (hkn : k ≤ n) {g : Fin n → ℝ} (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    Yr k g i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ordStat_mem_Icc (fun j => ?_) hk hkn
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h]; exact hg j

/-- **The rival quantile** `1-Y` has density `-D'`. -/
theorem map_Yr (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    (iid n u01).map (fun g => 1 - Yr k g i) = u01.withDensity fun q => ENNReal.ofReal (dD n k q) := by
  have hm : Measurable fun g : Fin n → ℝ => 1 - Yr k g i := measurable_const.sub (measurable_Yr i)
  haveI : IsProbabilityMeasure ((iid n u01).map fun g => 1 - Yr k g i) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have hbox : ∀ᵐ g ∂(iid n u01), ∀ j, g j ∈ Set.Icc (0 : ℝ) 1 := isLaw_u01.ae_box
  have hdens : ∀ q ∈ Set.Icc (0 : ℝ) 1, (u01.withDensity fun q => ENNReal.ofReal (dD n k q)) (Iic q) =
      ENNReal.ofReal (1 - D n k q) := by
    intro q hq
    rw [withDensity_apply _ measurableSet_Iic]
    unfold u01
    rw [Measure.restrict_restrict measurableSet_Iic]
    have e : Iic q ∩ Set.Icc 0 1 = Set.Icc 0 q := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hq.2⟩⟩
    rw [e, ← ofReal_integral_eq_lintegral_ofReal (continuous_dD.continuousOn.integrableOn_Icc)]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq.1]
      have h1 := integral_dD (n := n) hk hkn q
      have h2 := integral_dD (n := n) hk hkn 0
      rw [D_zero hk] at h2
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_dD (n := n) (k := k)).intervalIntegrable (μ := volume) 0 q)
        ((continuous_dD (n := n) (k := k)).intervalIntegrable (μ := volume) q 1)
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using dD_nonneg ht.1 (ht.2.trans hq.2)
  have hout : ∀ S : Set ℝ, MeasurableSet S → u01 S = 0 →
      (u01.withDensity fun q => ENNReal.ofReal (dD n k q)) S = 0 := fun S _ h =>
    withDensity_absolutelyContinuous _ _ h
  refine Measure.ext_of_Iic _ _ fun q => ?_
  rw [Measure.map_apply hm measurableSet_Iic]
  rcases lt_or_ge q 0 with h0 | h0
  · rw [hout _ measurableSet_Iic, ← nonpos_iff_eq_zero]
    · refine (measure_mono_ae (t := ∅) ?_).trans (by simp)
      filter_upwards [hbox] with g hg hg'
      have h1 := (Yr_mem hk hkn.le hg i).2
      have h2 : 1 - Yr k g i ≤ q := hg'
      exact absurd h2 (by linarith)
    · rw [← nonpos_iff_eq_zero]
      refine (measure_mono_ae (t := ∅) ?_).trans (by simp)
      filter_upwards [u01_ae] with z hz hz'
      exact absurd (hz.1.trans hz') (not_le.2 h0)
  rcases le_or_gt 1 q with h1 | h1
  · have e1 : (iid n u01) ((fun g => 1 - Yr k g i) ⁻¹' Iic q) = 1 := by
      refine (mem_ae_iff_prob_eq_one (hm measurableSet_Iic)).1 ?_
      filter_upwards [hbox] with g hg
      have h2 := (Yr_mem hk hkn.le hg i).1
      change 1 - Yr k g i ≤ q; linarith
    have e2 : (u01.withDensity fun q => ENNReal.ofReal (dD n k q)) (Iic q) =
        (u01.withDensity fun q => ENNReal.ofReal (dD n k q)) (Iic 1) := by
      rw [← Set.Iic_union_Ioc_eq_Iic h1]
      refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono Set.subset_union_left)
      rw [hout (Set.Ioc 1 q) measurableSet_Ioc, add_zero]
      rw [← nonpos_iff_eq_zero]
      refine (measure_mono_ae (t := ∅) ?_).trans (by simp)
      filter_upwards [u01_ae] with z hz hz'
      exact absurd hz.2 (not_le.2 hz'.1)
    rw [e1, e2, hdens 1 ⟨zero_le_one, le_rfl⟩, D_one hkn]; simp
  · rw [hdens q ⟨h0, h1.le⟩]
    have hq : 1 - q ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have e1 : (fun g : Fin n → ℝ => 1 - Yr k g i) ⁻¹' Iic q =
        {g | k ≤ cntOn (Finset.univ.erase i) (Ici (1 - q)) g} := by
      ext g
      have h2 : 1 - Yr k g i ≤ q ↔ 1 - q ≤ Yr k g i := by constructor <;> intro h <;> linarith
      change 1 - Yr k g i ≤ q ↔ _
      rw [h2]; unfold Yr
      rw [le_ordStat_iff _ hk hkn.le, cntOn_erase _ _ i, cntOn_erase_update, Function.update_self, if_neg, add_zero]
      · rfl
      · simp only [Set.mem_Ici, not_le]; linarith
    have hS : MeasurableSet {g : Fin n → ℝ | k ≤ cntOn (Finset.univ.erase i) (Ici (1 - q)) g} := by
      rw [← e1]; exact hm measurableSet_Iic
    have e2 : (iid n u01).real {g | k ≤ cntOn (Finset.univ.erase i) (Ici (1 - q)) g} = 1 - D n k q := by
      have h3 := integral_cntOn u01 (Finset.univ.erase i) (measurableSet_Ici (a := 1 - q))
        (fun j => if k ≤ j then (1 : ℝ) else 0)
      rw [u01_Ici hq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h3
      have h4 : ∫ g, (if k ≤ cntOn (Finset.univ.erase i) (Ici (1 - q)) g then (1 : ℝ) else 0) ∂(iid n u01) =
          (iid n u01).real {g | k ≤ cntOn (Finset.univ.erase i) (Ici (1 - q)) g} := by
        have := integral_indicator_const (μ := iid n u01) (1 : ℝ) hS
        rw [smul_eq_mul, mul_one] at this
        rw [← this]; congr 1; ext g; simp only [Set.indicator, Set.mem_setOf_eq]
      rw [← h4, h3, sub_sub_cancel]
      unfold D binE
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (sum_binP (n - 1) q)
      beta_reduce
      by_cases hj : j < k
      · rw [if_pos hj, if_neg (not_le.2 hj)]; ring
      · rw [if_neg hj, if_pos (not_lt.1 hj)]; ring
    rw [e1, ← e2, ofReal_measureReal]

end RMUA
