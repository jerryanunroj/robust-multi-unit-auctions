import RobustMultiUnitAuctions.Theorem5

/-!
# Quantiles with random marks (Appendix D.4)

A report `t` with an independent uniform mark `u` is assigned the grade `F(-∞,t)+uF{t}`. At truthful
reports grades are i.i.d. uniform. (The paper's quantile is one minus the grade.)
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b y z q : ℝ} {F : Measure ℝ}

/-- The uniform law on `[0,1]`. -/
noncomputable def u01 : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure u01 := ⟨by unfold u01; simp⟩

theorem u01_ae : ∀ᵐ u ∂u01, u ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem isLaw_u01 : IsLaw 0 1 u01 := ⟨inferInstance, by
  unfold u01; rw [Measure.restrict_apply measurableSet_Icc.compl]; simp⟩

theorem u01_Iic (hy : y ∈ Set.Icc (0 : ℝ) 1) : u01.real (Iic y) = y := by
  unfold u01
  rw [measureReal_restrict_apply measurableSet_Iic]
  have : Iic y ∩ Set.Icc 0 1 = Set.Icc 0 y := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hy.2⟩⟩
  rw [this, Real.volume_real_Icc]; simp [hy.1]

theorem u01_Iio_le (hy : 0 ≤ y) : u01.real (Iio y) ≤ y := by
  unfold u01
  rw [measureReal_restrict_apply measurableSet_Iio]
  have : Iio y ∩ Set.Icc 0 1 ⊆ Set.Icc 0 y := fun t h => ⟨h.2.1, le_of_lt h.1⟩
  refine (measureReal_mono this (by simp)).trans ?_
  rw [Real.volume_real_Icc]; simp [hy]

theorem u01_Ici (hy : y ∈ Set.Icc (0 : ℝ) 1) : u01.real (Ici y) = 1 - y := by
  unfold u01
  rw [measureReal_restrict_apply measurableSet_Ici]
  have : Ici y ∩ Set.Icc 0 1 = Set.Icc y 1 := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans h.1, h.2⟩⟩
  rw [this, Real.volume_real_Icc]; simp [hy.2]

theorem u01_Ioi (hy : y ∈ Set.Icc (0 : ℝ) 1) : u01.real (Ioi y) = 1 - y := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, u01_Iic hy]

/-- The grade of a report `t` with mark `u`. -/
noncomputable def grade (F : Measure ℝ) (t u : ℝ) : ℝ := F.real (Iio t) + u * F.real {t}

section
variable (F) [IsProbabilityMeasure F]

theorem Iic_eq (t : ℝ) : F.real (Iic t) = F.real (Iio t) + F.real {t} := by
  rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton t)]

theorem grade_mem (t : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    F.real (Iio t) ≤ grade F t u ∧ grade F t u ≤ F.real (Iic t) := by
  have h0 : 0 ≤ F.real {t} := measureReal_nonneg
  unfold grade; rw [Iic_eq]
  exact ⟨by linarith [mul_nonneg hu.1 h0], by linarith [mul_le_of_le_one_left h0 hu.2]⟩

theorem measurable_Iio_real : Measurable fun t => F.real (Iio t) :=
  Monotone.measurable fun _ _ h => measureReal_mono (Iio_subset_Iio h)

theorem measurable_atom_real : Measurable fun t => F.real {t} := by
  have h1 : Measurable fun t => F.real (Iic t) :=
    Monotone.measurable fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)
  have : (fun t => F.real {t}) = fun t => F.real (Iic t) - F.real (Iio t) := by
    ext t; rw [Iic_eq]; ring
  rw [this]; exact h1.sub (measurable_Iio_real F)

theorem measurable_grade : Measurable fun z : ℝ × ℝ => grade F z.1 z.2 :=
  ((measurable_Iio_real F).comp measurable_fst).add
    (measurable_snd.mul ((measurable_atom_real F).comp measurable_fst))

/-- A generalized inverse. -/
theorem exists_inverse (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t₀, F.real (Iio t₀) ≤ y ∧ y ≤ F.real (Iic t₀) := by
  have hc : ∀ t, ProbabilityTheory.cdf F t = F.real (Iic t) := fun t => ProbabilityTheory.cdf_eq_real F t
  set S := {t | y ≤ F.real (Iic t)}
  have hne : S.Nonempty := by
    have := (ProbabilityTheory.tendsto_cdf_atTop F).eventually (lt_mem_nhds hy.2)
    obtain ⟨t, ht⟩ := this.exists
    exact ⟨t, by rw [hc] at ht; exact ht.le⟩
  have hbd : BddBelow S := by
    have := (ProbabilityTheory.tendsto_cdf_atBot F).eventually (gt_mem_nhds hy.1)
    obtain ⟨t, ht⟩ := this.exists
    refine ⟨t, fun s hs => ?_⟩
    by_contra hlt
    rw [hc] at ht
    have : F.real (Iic s) ≤ F.real (Iic t) := measureReal_mono (Iic_subset_Iic.2 (not_le.1 hlt).le)
    exact absurd (le_trans hs this) (not_le.2 ht)
  refine ⟨sInf S, ?_, ?_⟩
  · obtain ⟨u, hu, hu1, hul⟩ := exists_seq_strictMono_tendsto (sInf S)
    have hU : Iio (sInf S) = ⋃ m, Iic (u m) := by
      ext t; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      exact ⟨fun ht => ((hul.eventually (lt_mem_nhds ht)).exists).imp fun _ h => h.le,
        fun ⟨m, hm⟩ => hm.trans_lt (hu1 m)⟩
    have hlim := tendsto_measure_iUnion_atTop (μ := F) (s := fun m => Iic (u m))
      fun i j h => Iic_subset_Iic.2 (hu.monotone h)
    rw [← hU] at hlim
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top F _)).comp hlim
    refine le_of_tendsto h2 (Eventually.of_forall fun m => ?_)
    have : u m ∉ S := fun h => not_le.2 (hu1 m) (csInf_le hbd h)
    exact (not_le.1 this).le
  · have h1 := ((ProbabilityTheory.cdf F).right_continuous (sInf S)).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rw [← hc]
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne ht
    rw [hc]
    exact le_trans hs (measureReal_mono (Iic_subset_Iic.2 hst.le))

theorem grade_lt_le (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    (F.prod u01).real {z | grade F z.1 z.2 < y} ≤ y := by
  obtain ⟨t₀, h1, h2⟩ := exists_inverse F hy
  set m := F.real {t₀}
  have hm0 : 0 ≤ m := measureReal_nonneg
  rw [Iic_eq] at h2
  have hsub : ∀ᵐ z ∂(F.prod u01), z ∈ {z : ℝ × ℝ | grade F z.1 z.2 < y} →
      z ∈ (Iio t₀ ×ˢ Set.univ ∪ {t₀} ×ˢ {u | F.real (Iio t₀) + u * m < y} : Set (ℝ × ℝ)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae u01_ae] with z hz hg
    have h3 := grade_mem F z.1 hz
    rcases lt_trichotomy z.1 t₀ with h | h | h
    · exact Or.inl ⟨h, mem_univ _⟩
    · refine Or.inr ⟨h, ?_⟩
      change grade F z.1 z.2 < y at hg
      unfold grade at hg; rw [h] at hg; exact hg
    · exfalso
      have h4 : F.real (Iic t₀) ≤ F.real (Iio z.1) := measureReal_mono (Iic_subset_Iio.2 h)
      rw [Iic_eq] at h4
      change grade F z.1 z.2 < y at hg
      linarith [h3.1]
  have hle : (F.prod u01).real {z | grade F z.1 z.2 < y} ≤
      (F.prod u01).real (Iio t₀ ×ˢ Set.univ ∪ {t₀} ×ˢ {u | F.real (Iio t₀) + u * m < y}) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  refine hle.trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one]
  rcases eq_or_lt_of_le hm0 with h | h
  · change _ + m * _ ≤ _
    rw [← h, zero_mul, add_zero]; exact h1
  · have e : {u | F.real (Iio t₀) + u * m < y} = Iio ((y - F.real (Iio t₀)) / m) := by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_Iio]; rw [lt_div_iff₀ h]
      constructor <;> intro h <;> linarith
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left (u01_Iio_le (div_nonneg (sub_nonneg.2 h1) hm0)) hm0
    rw [mul_div_cancel₀ _ h.ne'] at h4
    change _ + m * _ ≤ _
    linarith

theorem le_grade_le (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    y ≤ (F.prod u01).real {z | grade F z.1 z.2 ≤ y} := by
  obtain ⟨t₀, h1, h2⟩ := exists_inverse F hy
  set m := F.real {t₀}
  have hm0 : 0 ≤ m := measureReal_nonneg
  rw [Iic_eq] at h2
  set y' := min 1 (if m = 0 then 1 else (y - F.real (Iio t₀)) / m)
  have hy' : y' ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (sub_nonneg.2 h1) hm0
  have hmy : m * y' = y - F.real (Iio t₀) ∨ (m = 0 ∧ y ≤ F.real (Iio t₀)) := by
    by_cases h : m = 0
    · right; exact ⟨h, by linarith⟩
    · left
      have hm : 0 < m := lt_of_le_of_ne hm0 (Ne.symm h)
      have : (y - F.real (Iio t₀)) / m ≤ 1 := (div_le_one hm).2 (by linarith)
      simp only [y', if_neg h, min_eq_right this]; field_simp
  have hsub : ∀ᵐ z ∂(F.prod u01),
      z ∈ (Iio t₀ ×ˢ Set.univ ∪ {t₀} ×ˢ Iic y' : Set (ℝ × ℝ)) → z ∈ {z : ℝ × ℝ | grade F z.1 z.2 ≤ y} := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae u01_ae] with z hz hg
    have h3 := grade_mem F z.1 hz
    change grade F z.1 z.2 ≤ y
    rcases hg with ⟨h, -⟩ | ⟨h, hu⟩
    · exact (h3.2.trans (measureReal_mono (Iic_subset_Iio.2 h))).trans h1
    · have h' : z.1 = t₀ := h
      unfold grade; rw [h']
      have h5 : z.2 * m ≤ m * y' := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu hm0
      change _ + z.2 * m ≤ _
      rcases hmy with h6 | ⟨h6, h7⟩
      · linarith
      · rw [h6] at h5 ⊢; linarith
  have hle : (F.prod u01).real (Iio t₀ ×ˢ Set.univ ∪ {t₀} ×ˢ Iic y') ≤
      (F.prod u01).real {z | grade F z.1 z.2 ≤ y} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  refine le_trans ?_ hle
  rw [measureReal_union (Set.disjoint_left.2 fun z hz hz' => absurd (show z.1 = t₀ from hz'.1) (ne_of_lt hz.1))
    ((measurableSet_singleton _).prod measurableSet_Iic),
    measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one, u01_Iic hy']
  change _ ≤ _ + m * y'
  rcases hmy with h6 | ⟨h6, h7⟩
  · linarith
  · rw [h6]; linarith

/-- **Grades are uniform.** -/
theorem map_grade : (F.prod u01).map (fun z => grade F z.1 z.2) = u01 := by
  have hm := measurable_grade F
  haveI : IsProbabilityMeasure ((F.prod u01).map fun z => grade F z.1 z.2) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [← measureReal_eq_measureReal_iff, map_measureReal_apply hm measurableSet_Iic]
  change (F.prod u01).real {z | grade F z.1 z.2 ≤ y} = _
  have hmem : ∀ᵐ z ∂(F.prod u01), grade F z.1 z.2 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae u01_ae] with z hz
    have h3 := grade_mem F z.1 hz
    exact ⟨measureReal_nonneg.trans h3.1, h3.2.trans measureReal_le_one⟩
  have hup : ∀ y' ∈ Set.Ioo (0 : ℝ) 1, y < y' → (F.prod u01).real {z | grade F z.1 z.2 ≤ y} ≤ y' :=
    fun y' hy' h => (measureReal_mono fun z hz => lt_of_le_of_lt hz h).trans (grade_lt_le F hy')
  rcases lt_or_ge y 0 with h0 | h0
  · have e1 : (F.prod u01).real {z | grade F z.1 z.2 ≤ y} = 0 := by
      rw [measureReal_eq_zero_iff, ← nonpos_iff_eq_zero]
      refine (measure_mono_ae (t := ∅) ?_).trans (by simp)
      filter_upwards [hmem] with z hz hz'
      exact absurd (hz.1.trans hz') (not_le.2 h0)
    have e2 : u01.real (Iic y) = 0 := by
      rw [measureReal_eq_zero_iff, ← nonpos_iff_eq_zero]
      refine (measure_mono_ae (t := ∅) ?_).trans (by simp)
      filter_upwards [u01_ae] with z hz hz'
      exact absurd (hz.1.trans hz') (not_le.2 h0)
    rw [e1, e2]
  rcases le_or_gt 1 y with h1 | h1
  · have e1 : (F.prod u01).real {z | grade F z.1 z.2 ≤ y} = 1 := by
      rw [measureReal_def, (mem_ae_iff_prob_eq_one (s := {z : ℝ × ℝ | grade F z.1 z.2 ≤ y}) (hm measurableSet_Iic)).1 ?_]; · simp
      exact hmem.mono fun z hz => hz.2.trans h1
    have e2 : u01.real (Iic y) = 1 := by
      rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).1 ?_]; · simp
      exact u01_ae.mono fun z hz => hz.2.trans h1
    rw [e1, e2]
  rw [u01_Iic ⟨h0, h1.le⟩]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    rcases lt_or_ge c 1 with h2 | h2
    · exact hup c ⟨h0.trans_lt hc, h2⟩ hc
    · exact measureReal_le_one.trans h2
  · rcases eq_or_lt_of_le h0 with h2 | h2
    · rw [← h2]; exact measureReal_nonneg
    · exact le_grade_le F ⟨h2, h1⟩

end

end RMUA
