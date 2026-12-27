import RobustMultiUnitAuctions.GapLaw

/-!
# From the first-order condition to threshold densities

If `F` is worst for a lottery and gives positive density to `(s,b)` and an atom to `b`, then both
threshold measures are absolutely continuous on `(s,b]` and their densities solve a linear equation.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam s : ℝ}

section nec
variable (ℓ : Lottery a b) {F : Measure ℝ}

/-- The right side `λA'(q_t) - G(t)C'(q_t)` of the control equation. -/
noncomputable def rhoF (n k : ℕ) (lam : ℝ) (ℓ : Lottery a b) (F : Measure ℝ) (z : ℝ) : ℝ :=
  lam * (n * D n k (tail F z)) - ℓ.cdf z * dC n k (tail F z)

theorem measurable_rhoF [IsProbabilityMeasure F] : Measurable (rhoF n k lam ℓ F) :=
  ((continuous_nD.measurable.comp (measurable_tail F)).const_mul lam).sub
    (ℓ.cdf_mono.measurable.mul (continuous_dC.measurable.comp (measurable_tail F)))

theorem dC_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ dC n k q :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (binP_nonneg hq.1 hq.2))

theorem dAP_pos (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < dAP n k q := by
  rw [dAP_eq hkn.le (by omega) h1]
  exact div_pos (mul_pos (by exact_mod_cast (by omega : 0 < n)) (J_pos hk hkn h0 h1))
    (pow_pos (sub_pos.2 h1) 2)

theorem dAP_nonneg (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ dAP n k q := by
  have h1 : Set.Icc (0 : ℝ) 1 ⊆ {q | 0 ≤ dAP n k q} := by
    rw [← closure_Ico (zero_ne_one (α := ℝ))]
    exact closure_minimal (fun q hq => (dAP_pos hk hkn hq.1 hq.2).le)
      (isClosed_le continuous_const continuous_dAP)
  exact h1 hq

theorem rhoF_le [IsProbabilityMeasure F] (hlam : 0 ≤ lam) (z : ℝ) : rhoF n k lam ℓ F z ≤ lam * n := by
  have h1 := tail_mem F z
  have h2 := mul_nonneg (ℓ.cdf_mem z).1 (dC_nonneg (n := n) (k := k) h1)
  have h3 := D_le_one (n := n) (k := k) h1.1 h1.2
  have h4 : lam * (n * D n k (tail F z)) ≤ lam * (n * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) hlam
  unfold rhoF; linarith

/-- If the variation vanishes a.e. on `(s,b)`, it vanishes everywhere on `[s,b)`. -/
theorem lotVar_eq_zero (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 ≤ lam) (ha : 0 ≤ a) [IsProbabilityMeasure F]
    (hle : ∀ t ∈ Set.Icc a b, lotVar n k a b lam ℓ F t ≤ 0) (has : a ≤ s)
    (hz : ∀ᵐ t ∂(volume.restrict (Set.Ioo s b)), lotVar n k a b lam ℓ F t = 0) :
    ∀ t ∈ Set.Ico s b, lotVar n k a b lam ℓ F t = 0 := by
  intro t ht
  refine le_antisymm (hle t ⟨has.trans ht.1, ht.2.le⟩) ?_
  by_contra hcon
  push Not at hcon
  set φ := -lotVar n k a b lam ℓ F t with hφ
  have hφ0 : 0 < φ := by linarith
  set e := min (b - t) (φ / (2 * (lam * n + 1)))
  have he : 0 < e := lt_min (sub_pos.2 ht.2) (by positivity)
  obtain ⟨t1, ht1, h1⟩ : ∃ t1 ∈ Set.Ioo t (t + e), lotVar n k a b lam ℓ F t1 = 0 := by
    by_contra hno
    push Not at hno
    have h2 : volume.restrict (Set.Ioo s b) {t | ¬ lotVar n k a b lam ℓ F t = 0} = 0 := hz
    rw [Measure.restrict_apply' measurableSet_Ioo] at h2
    have h3 : Set.Ioo t (t + e) ⊆ {t | ¬ lotVar n k a b lam ℓ F t = 0} ∩ Set.Ioo s b := fun z hz1 =>
      ⟨hno z hz1, ht.1.trans_lt hz1.1, by linarith [hz1.2, min_le_left (b - t) (φ / (2 * (lam * n + 1)))]⟩
    have h4 : volume (Set.Ioo t (t + e)) = 0 := measure_mono_null h3 h2
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h4; linarith
  have ht1b : t1 ≤ b := by linarith [ht1.2, min_le_left (b - t) (φ / (2 * (lam * n + 1)))]
  have hat := has.trans ht.1
  have h2 := lotVar_sub (n := n) (k := k) (lam := lam) ℓ (F := F) hat ht1.1.le ht1b
  have h3 : ∫ z in t..t1, rhoF n k lam ℓ F z ≤ (t1 - t) * (lam * n) := by
    have := intervalIntegral.integral_mono_on ht1.1.le (g := fun _ => lam * n)
      (f := rhoF n k lam ℓ F) (μ := volume) ?_ intervalIntegrable_const fun z _ => rhoF_le ℓ hlam z
    · rw [intervalIntegral.integral_const, smul_eq_mul] at this; exact this
    · exact ((intervalIntegrable_comp_tail F (continuous_nD (n := n) (k := k)) _ _).const_mul lam).sub (by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht1.1.le]
        exact integrable_term ℓ.cdf_mono.measurable (bd_cdf ℓ _) (continuous_dC (n := n) (k := k)) goodE_Ioi F)
  have h4 : 0 ≤ ∫ z in Set.Ioc t t1, z * (n * D n k (wtail F z)) ∂ℓ.KV :=
    setIntegral_nonneg measurableSet_Ioc fun z hz1 => mul_nonneg (ha.trans (hat.trans hz1.1.le))
      (mul_nonneg (Nat.cast_nonneg _) (D_nonneg (wtail_nonneg F z) (wtail_le_one F z)))
  have h5 : 0 ≤ ∫ z in Set.Ioc t t1, (z - a) * dAP n k (wtail F z) ∂ℓ.KP :=
    setIntegral_nonneg measurableSet_Ioc fun z hz1 => mul_nonneg (by linarith [hz1.1])
      (dAP_nonneg hk hkn (wtail_mem F z))
  have h6 : (t1 - t) * (lam * n) ≤ φ / 2 := by
    have h7 : t1 - t ≤ φ / (2 * (lam * n + 1)) := by
      linarith [ht1.2, min_le_right (b - t) (φ / (2 * (lam * n + 1)))]
    have h8 : 0 ≤ lam * n := by positivity
    calc _ ≤ φ / (2 * (lam * n + 1)) * (lam * n) := mul_le_mul_of_nonneg_right h7 h8
      _ = φ / 2 * (lam * n / (lam * n + 1)) := by field_simp
      _ ≤ φ / 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [div_le_one (by linarith)]; linarith
      _ = _ := mul_one _
  unfold rhoF at h3
  rw [h1] at h2
  linarith

/-- **Densities of the thresholds.** -/
theorem exists_densities (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 ≤ lam) (ha : 0 ≤ a) [IsProbabilityMeasure F]
    (has : a ≤ s) (hsb : s ≤ b) (hz : ∀ t ∈ Set.Icc s b, lotVar n k a b lam ℓ F t = 0)
    (hw : ∀ t ∈ Set.Ioc s b, wtail F t < 1) :
    ∃ gV gP : ℝ → ℝ, Measurable gV ∧ Measurable gP ∧ (∀ t, 0 ≤ gV t) ∧ (∀ t, 0 ≤ gP t) ∧
      IntegrableOn gV (Set.Ioc s b) ∧ IntegrableOn gP (Set.Ioc s b) ∧
      ℓ.KV.restrict (Set.Ioc s b) =
        (volume.restrict (Set.Ioc s b)).withDensity (fun t => ENNReal.ofReal (gV t)) ∧
      ℓ.KP.restrict (Set.Ioc s b) =
        (volume.restrict (Set.Ioc s b)).withDensity (fun t => ENNReal.ofReal (gP t)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioc s b)), t * (n * D n k (wtail F t)) * gV t +
        (t - a) * dAP n k (wtail F t) * gP t = rhoF n k lam ℓ F t) ∧
      ∀ t ∈ Set.Icc s b, ℓ.cdf t = ℓ.cdf s + ∫ z in s..t, (gV z + gP z) := by
  set μ₀ := volume.restrict (Set.Ioc s b) with hμ₀
  set mV : ℝ → ℝ := fun t => t * (n * D n k (wtail F t)) with hmV
  set mP : ℝ → ℝ := fun t => (t - a) * dAP n k (wtail F t) with hmP
  have mmV : Measurable mV := measurable_id.mul (continuous_nD.measurable.comp (measurable_wtail F))
  have mmP : Measurable mP :=
    (measurable_id.sub_const a).mul (continuous_dAP.measurable.comp (measurable_wtail F))
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have posV : ∀ t ∈ Set.Ioc s b, 0 < mV t := fun t ht =>
    mul_pos (ha.trans_lt (has.trans_lt ht.1)) (mul_pos hn (D_pos hk (wtail_nonneg F t) (hw t ht)))
  have posP : ∀ t ∈ Set.Ioc s b, 0 < mP t := fun t ht =>
    mul_pos (sub_pos.2 (has.trans_lt ht.1)) (dAP_pos hk hkn (wtail_nonneg F t) (hw t ht))
  have iV : Integrable mV ℓ.KV := integrable_term measurable_id (bd_id ℓ) continuous_nD goodE_Ici F
  have iP : Integrable mP ℓ.KP :=
    integrable_term (measurable_id.sub_const a) (bd_sub ℓ) continuous_dAP goodE_Ici F
  have mρ := measurable_rhoF (n := n) (k := k) (lam := lam) ℓ (F := F)
  have iρ : Integrable (rhoF n k lam ℓ F) μ₀ := by
    have h1 : Integrable (fun z => lam * (n * D n k (F.real (Set.Ioi z)))) μ₀ :=
      integrable_term (W := |lam|) measurable_const (Eventually.of_forall fun _ => le_rfl) continuous_nD goodE_Ioi F
    exact h1.sub (integrable_term ℓ.cdf_mono.measurable (bd_cdf ℓ _) continuous_dC goodE_Ioi F)
  -- the measure identity
  set νV := (ℓ.KV.restrict (Set.Ioc s b)).withDensity fun t => ENNReal.ofReal (mV t)
  set νP := (ℓ.KP.restrict (Set.Ioc s b)).withDensity fun t => ENNReal.ofReal (mP t)
  have fV : IsFiniteMeasure νV := isFiniteMeasure_withDensity_ofReal iV.restrict.2
  have fP : IsFiniteMeasure νP := isFiniteMeasure_withDensity_ofReal iP.restrict.2
  have fn : IsFiniteMeasure (μ₀.withDensity fun t => ENNReal.ofReal (-rhoF n k lam ℓ F t)) :=
    isFiniteMeasure_withDensity_ofReal iρ.neg.2
  have fρ : IsFiniteMeasure (μ₀.withDensity fun t => ENNReal.ofReal (rhoF n k lam ℓ F t)) :=
    isFiniteMeasure_withDensity_ofReal iρ.2
  have hid : νV + νP + μ₀.withDensity (fun t => ENNReal.ofReal (-rhoF n k lam ℓ F t)) =
      μ₀.withDensity fun t => ENNReal.ofReal (rhoF n k lam ℓ F t) := by
    refine Measure.ext_of_Ioc _ _ fun a' b' _ => ?_
    have hset : Set.Ioc a' b' ∩ Set.Ioc s b = Set.Ioc (max a' s) (min b' b) := Set.Ioc_inter_Ioc
    rw [Measure.add_apply, Measure.add_apply, withDensity_apply _ measurableSet_Ioc,
      withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
      withDensity_apply _ measurableSet_Ioc, hμ₀, Measure.restrict_restrict measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hset]
    rcases le_or_gt (min b' b) (max a' s) with h | h
    · rw [Set.Ioc_eq_empty (not_lt.2 h)]; simp
    set t0 := max a' s
    set t1 := min b' b
    have h0 : t0 ∈ Set.Icc s b := ⟨le_max_right _ _, h.le.trans (min_le_right _ _)⟩
    have h1 : t1 ∈ Set.Icc s b := ⟨h0.1.trans h.le, min_le_right _ _⟩
    have hsub : Set.Ioc t0 t1 ⊆ Set.Ioc s b := Set.Ioc_subset_Ioc h0.1 h1.2
    have e := lotVar_sub (n := n) (k := k) (lam := lam) ℓ (F := F) (has.trans h0.1) h.le h1.2
    rw [hz t0 h0, hz t1 h1] at e
    have iρ' : IntegrableOn (rhoF n k lam ℓ F) (Set.Ioc t0 t1) := iρ.mono_measure (Measure.restrict_mono hsub le_rfl)
    rw [← ofReal_integral_eq_lintegral_ofReal iV.integrableOn
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (posV t (hsub ht)).le),
      ← ofReal_integral_eq_lintegral_ofReal iP.integrableOn
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (posP t (hsub ht)).le)]
    have hVn : 0 ≤ ∫ z in Set.Ioc t0 t1, mV z ∂ℓ.KV :=
      setIntegral_nonneg measurableSet_Ioc fun z hz1 => (posV z (hsub hz1)).le
    have hPn : 0 ≤ ∫ z in Set.Ioc t0 t1, mP z ∂ℓ.KP :=
      setIntegral_nonneg measurableSet_Ioc fun z hz1 => (posP z (hsub hz1)).le
    have hpart := integral_eq_lintegral_pos_part_sub_lintegral_neg_part iρ'
    have l1 : ∫⁻ z in Set.Ioc t0 t1, ENNReal.ofReal (rhoF n k lam ℓ F z) ≠ ⊤ := iρ'.lintegral_lt_top.ne
    have l2 : ∫⁻ z in Set.Ioc t0 t1, ENNReal.ofReal (-rhoF n k lam ℓ F z) ≠ ⊤ := iρ'.neg.lintegral_lt_top.ne
    rw [← ENNReal.ofReal_add hVn hPn, ← ENNReal.toReal_eq_toReal_iff' (by simp [l2]) l1,
      ENNReal.toReal_add (by simp) l2, ENNReal.toReal_ofReal (add_nonneg hVn hPn)]
    rw [intervalIntegral.integral_of_le h.le] at e
    change 0 - 0 = (∫ z in Set.Ioc t0 t1, rhoF n k lam ℓ F z) - (∫ z in Set.Ioc t0 t1, mV z ∂ℓ.KV) -
      ∫ z in Set.Ioc t0 t1, mP z ∂ℓ.KP at e
    linarith
  -- absolute continuity
  have hac : νV + νP ≪ μ₀ := by
    refine (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)).trans
      (hid ▸ withDensity_absolutelyContinuous _ _)
  have acV : ℓ.KV.restrict (Set.Ioc s b) ≪ μ₀ := by
    refine (withDensity_absolutelyContinuous' (f := fun t => ENNReal.ofReal (mV t))
      (by fun_prop) ?_).trans ((Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)).trans hac)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa using posV t ht
  have acP : ℓ.KP.restrict (Set.Ioc s b) ≪ μ₀ := by
    refine (withDensity_absolutelyContinuous' (f := fun t => ENNReal.ofReal (mP t))
      (by fun_prop) ?_).trans ((Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).trans hac)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa using posP t ht
  set gV : ℝ → ℝ := fun t => ((ℓ.KV.restrict (Set.Ioc s b)).rnDeriv μ₀ t).toReal
  set gP : ℝ → ℝ := fun t => ((ℓ.KP.restrict (Set.Ioc s b)).rnDeriv μ₀ t).toReal
  have mgV : Measurable gV := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have mgP : Measurable gP := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have igV : Integrable gV μ₀ := Measure.integrable_toReal_rnDeriv
  have igP : Integrable gP μ₀ := Measure.integrable_toReal_rnDeriv
  have eV : ℓ.KV.restrict (Set.Ioc s b) = μ₀.withDensity fun t => ENNReal.ofReal (gV t) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ acV]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top (ℓ.KV.restrict (Set.Ioc s b)) μ₀] with t ht
    exact (ENNReal.ofReal_toReal ht.ne).symm
  have eP : ℓ.KP.restrict (Set.Ioc s b) = μ₀.withDensity fun t => ENNReal.ofReal (gP t) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ acP]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top (ℓ.KP.restrict (Set.Ioc s b)) μ₀] with t ht
    exact (ENNReal.ofReal_toReal ht.ne).symm
  have nV : ∀ t, 0 ≤ gV t := fun _ => ENNReal.toReal_nonneg
  have nP : ∀ t, 0 ≤ gP t := fun _ => ENNReal.toReal_nonneg
  refine ⟨gV, gP, mgV, mgP, nV, nP, igV, igP, eV, eP, ?_, fun t ht => ?_⟩
  · have e1 : νV = μ₀.withDensity fun t => ENNReal.ofReal (gV t) * ENNReal.ofReal (mV t) := by
      simp only [νV]; rw [eV, ← withDensity_mul _ (by fun_prop) (by fun_prop)]; rfl
    have e2 : νP = μ₀.withDensity fun t => ENNReal.ofReal (gP t) * ENNReal.ofReal (mP t) := by
      simp only [νP]; rw [eP, ← withDensity_mul _ (by fun_prop) (by fun_prop)]; rfl
    rw [e1, e2, ← withDensity_add_left (by fun_prop), ← withDensity_add_left (by fun_prop)] at hid
    have h1 := (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).1 hid
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with t h2 ht
    simp only [Pi.add_apply] at h2
    have pV := posV t ht
    have pP := posP t ht
    rw [← ENNReal.ofReal_mul (nV t), ← ENNReal.ofReal_mul (nP t),
      ← ENNReal.ofReal_add (mul_nonneg (nV t) pV.le) (mul_nonneg (nP t) pP.le)] at h2
    have hsum : 0 ≤ gV t * mV t + gP t * mP t :=
      add_nonneg (mul_nonneg (nV t) pV.le) (mul_nonneg (nP t) pP.le)
    change mV t * gV t + mP t * gP t = _
    rcases le_total 0 (rhoF n k lam ℓ F t) with h3 | h3
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -rhoF n k lam ℓ F t ≤ 0), add_zero,
        ENNReal.ofReal_eq_ofReal_iff hsum h3] at h2
      linarith
    · rw [ENNReal.ofReal_of_nonpos h3, add_eq_zero, ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero] at h2
      linarith [h2.1, h2.2]
  · have hsub : Set.Ioc s t ⊆ Set.Ioc s b := Set.Ioc_subset_Ioc_right ht.2
    have e0 : Set.Iic t = Set.Iic s ∪ Set.Ioc s t := (Set.Iic_union_Ioc_eq_Iic ht.1).symm
    have key : ∀ (K : Measure ℝ) [IsFiniteMeasure K] (g : ℝ → ℝ), Measurable g → (∀ t, 0 ≤ g t) →
        Integrable g μ₀ → K.restrict (Set.Ioc s b) = μ₀.withDensity (fun t => ENNReal.ofReal (g t)) →
        K.real (Set.Ioc s t) = ∫ z in Set.Ioc s t, g z := by
      intro K _ g hg hg0 hgi hK
      have h1 : K (Set.Ioc s t) = K.restrict (Set.Ioc s b) (Set.Ioc s t) := by
        rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.2 hsub]
      have h2 : IntegrableOn g (Set.Ioc s t) := hgi.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [measureReal_def, h1, hK, withDensity_apply _ measurableSet_Ioc, hμ₀,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 hsub,
        ← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hg0),
        ENNReal.toReal_ofReal (integral_nonneg hg0)]
    unfold Lottery.cdf
    rw [e0, measureReal_union (show Disjoint (Set.Iic s) (Set.Ioc s t) from
        Set.disjoint_left.2 fun z h1 h2 => not_lt.2 h1 h2.1) measurableSet_Ioc,
      measureReal_add_apply (s := Set.Ioc s t), key ℓ.KV gV mgV nV igV eV, key ℓ.KP gP mgP nP igP eP,
      intervalIntegral.integral_of_le ht.1, integral_add
        (igV.mono_measure (Measure.restrict_mono hsub le_rfl))
        (igP.mono_measure (Measure.restrict_mono hsub le_rfl))]

end nec
end RMUA
