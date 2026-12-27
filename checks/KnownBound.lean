import RobustMultiUnitAuctions

/-!
A direct check of equation (D-3) in Appendix D.4. The main library takes a
shorter route to Proposition 4. Here we check the running supremum in the text.
-/

open RMUA MeasureTheory Set
namespace KnownBound
noncomputable section

variable {n k : ℕ} {a lam : ℝ} {F : Measure ℝ}

-- Extend to negative arguments by zero. Including the point 0 is harmless.
def running (F : Measure ℝ) (a q : ℝ) : ℝ :=
  sSup ((fun z => z * vq F a z) '' Icc 0 (max q 0))

section
variable [IsProbabilityMeasure F]

theorem bounds (ha : a ≤ 1) (q : ℝ) :
    (∀ t ∈ Icc 0 (max q 0), t * vq F a t ≤ running F a q) ∧
    running F a q ≤ max q 0 := by
  have hx : (0 : ℝ) ∈ Icc 0 (max q 0) := ⟨le_rfl, le_max_right _ _⟩
  have ub : ∀ y ∈ (fun z => z * vq F a z) '' Icc 0 (max q 0), y ≤ max q 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (mul_le_of_le_one_right hz.1 (vq_mem ha z).2).trans hz.2
  exact ⟨fun t ht => le_csSup ⟨_, ub⟩ ⟨t, ht, rfl⟩, csSup_le ⟨_, 0, hx, rfl⟩ ub⟩

theorem running_mono (ha : a ≤ 1) : Monotone (running F a) := by
  intro x y h
  have hx : (0 : ℝ) ∈ Icc 0 (max x 0) := ⟨le_rfl, le_max_right _ _⟩
  refine csSup_le ⟨_, 0, hx, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (bounds ha y).1 z ⟨hz.1, hz.2.trans (max_le_max h le_rfl)⟩

-- Choose the first quantile where revenue reaches R(q) - ε. The infimum
-- works even at a jump because v is nonincreasing and at most one.
theorem selector (ha : a ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ z : ℝ → ℝ, Monotone z ∧ ∀ q ∈ Icc (0 : ℝ) 1,
      z q ∈ Icc 0 q ∧ running F a q - ε ≤ z q * vq F a (z q) := by
  let S := fun q => {t : ℝ | 0 ≤ t ∧ running F a q - ε ≤ t * vq F a t}
  let z := fun q => sInf (S q)
  have lb (q : ℝ) : BddBelow (S q) := ⟨0, fun _ h => h.1⟩
  have some_t (q : ℝ) : ∃ t ∈ S q, t ≤ max q 0 := by
    have hx : (0 : ℝ) ∈ Icc 0 (max q 0) := ⟨le_rfl, le_max_right _ _⟩
    have hn : ((fun t => t * vq F a t) '' Icc 0 (max q 0)).Nonempty := ⟨_, 0, hx, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, ht'⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ he)
    exact ⟨t, ⟨ht.1, ht'.le⟩, ht.2⟩
  have ne (q : ℝ) : (S q).Nonempty := (some_t q).imp fun _ h => h.1
  refine ⟨z, ?_, ?_⟩
  · intro x y h
    exact csInf_le_csInf (lb x) (ne y) (fun _ ht =>
      ⟨ht.1, (sub_le_sub (running_mono (F := F) ha h) (le_refl ε)).trans ht.2⟩)
  intro q hq
  obtain ⟨u, hu, huq⟩ := some_t q
  rw [max_eq_left hq.1] at huq
  have hz : 0 ≤ z q := le_csInf (ne q) (fun _ ht => ht.1)
  refine ⟨⟨hz, (csInf_le (lb q) hu).trans huq⟩, ?_⟩
  by_contra! h
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt (ne q)
    (lt_add_of_pos_right (z q) (sub_pos.mpr h))
  have hzt : z q ≤ t := csInf_le (lb q) ht
  have h1 := mul_le_mul_of_nonneg_left (vq_antitone (F := F) ha hzt) ht.1
  have h2 := mul_le_of_le_one_right (sub_nonneg.mpr hzt) (vq_mem (F := F) ha (z q)).2
  linarith [ht.2]

theorem running_eq (ha0 : 0 ≤ a) (ha : a ≤ 1) {q : ℝ} (hq : 0 < q) :
    running F a q = sSup ((fun z => z * vq F a z) '' Ioc 0 q) := by
  let T := (fun z => z * vq F a z) '' Ioc 0 q
  have hqT : q * vq F a q ∈ T := ⟨q, ⟨hq, le_rfl⟩, rfl⟩
  have hle : ∀ y ∈ T, y ≤ running F a q := by
    rintro _ ⟨z, hz, rfl⟩
    exact (bounds ha q).1 z ⟨hz.1.le, hz.2.trans (le_max_left _ _)⟩
  have hb : BddAbove T := ⟨_, hle⟩
  refine le_antisymm ?_ (csSup_le ⟨_, hqT⟩ hle)
  unfold running
  rw [max_eq_left hq.le]
  refine csSup_le ⟨_, q, ⟨hq.le, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hz'
  · simp only [zero_mul]
    exact (mul_nonneg hq.le (ha0.trans (vq_mem ha q).1)).trans (le_csSup hb hqT)
  · exact le_csSup hb ⟨z, ⟨hz', hz.2⟩, rfl⟩

end

private theorem weighted {f g : ℝ → ℝ} (hf : Continuous f) (hg : Measurable g)
    (hb : ∀ q ∈ Ioc (0 : ℝ) 1, g q ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun q => f q * g q) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine Integrable.of_bound (C := C) (hf.measurable.mul hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  rw [norm_mul, Real.norm_eq_abs (g q), abs_of_nonneg (hb q hq).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb q hq).2).trans (hC q ⟨hq.1.le, hq.2⟩)

-- The display in the paper, including finiteness near zero. The inner infimum
-- ranges over all standard mechanisms, with no attainment hypothesis.
theorem knownBound (hk : 1 ≤ k) (hkn : k < n) (hw : 0 < lam)
    (ha0 : 0 ≤ a) (ha : a ≤ 1) (hF : IsLaw a 1 F) :
    let integrand := fun q => (lam * D n k q / q - dD n k q) * running F a q
    IntervalIntegrable integrand volume 0 1 ∧
    (⨅ M ∈ standard n k a 1, loss lam M F) ≤
      ((n * ∫ q in (0 : ℝ)..1, integrand q : ℝ) : EReal) := by
  haveI := hF.prob
  intro integrand
  let R := running F a
  have rm : Measurable R := (running_mono ha).measurable
  have br (q : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1) : q * vq F a q ≤ R q ∧ R q ≤ q := by
    have h := bounds (F := F) ha q
    rw [max_eq_left hq.1.le] at h
    exact ⟨h.1 q ⟨hq.1.le, le_rfl⟩, h.2⟩
  have hnon (q : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1) : 0 ≤ R q :=
    (mul_nonneg hq.1.le (ha0.trans (vq_mem ha q).1)).trans (br q hq).1
  have ir := weighted (f := dD n k) continuous_dD rm
    (fun q hq => ⟨hnon q hq, (br q hq).2.trans hq.2⟩)
  have ip := weighted (f := D n k) continuous_D (rm.div measurable_id)
    (fun q hq => ⟨div_nonneg (hnon q hq) hq.1.le, (div_le_one hq.1).mpr (br q hq).2⟩)
  have ii : IntervalIntegrable integrand volume 0 1 := by
    convert (ip.const_mul lam).sub ir using 1
    funext q
    simp only [integrand, R, id_eq, div_eq_mul_inv]
    ring
  refine ⟨ii, ?_⟩
  let B := (n : ℝ) * ∫ q in (0 : ℝ)..1, integrand q
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨r, hr, hr'⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have hrb : B < r := EReal.coe_lt_coe_iff.mp hr
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let ε := (r - B) / n
  have he : 0 < ε := div_pos (sub_pos.mpr hrb) hn
  obtain ⟨z, hm, hz⟩ := selector (F := F) ha he
  obtain ⟨M, _, hs, hrev⟩ := known_revenue hk hkn ha0 ha hF hm.measurable (fun q hq => (hz q hq).1)
  refine (iInf₂_le (f := fun N _ => loss lam N F) M.toMechanism hs).trans
    (le_trans ((loss_le_iff _ _ _ _).mpr (le_trans (EReal.coe_le_coe_iff.mpr ?_) hrev)) hr'.le)
  let G := fun q => z q * vq F a (z q)
  have ig := weighted (f := dD n k) (g := G) continuous_dD
    (hm.measurable.mul ((measurable_vq ha).comp hm.measurable)) (by
      intro q hq
      obtain ⟨a, b⟩ := (hz q ⟨hq.1.le, hq.2⟩).1
      have hv := vq_mem (F := F) ha (z q)
      exact ⟨mul_nonneg a (ha0.trans hv.1), mul_le_one₀ (b.trans hq.2) (ha0.trans hv.1) hv.2⟩)
  obtain ⟨iv, hf⟩ := Bench_vq hk hkn.le ha hF
  have ie : IntervalIntegrable (fun q => ε * dD n k q) volume 0 1 :=
    (continuous_dD.const_mul ε).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((iv.const_mul lam).sub ig) (ii.add ie) (by
      intro q hq
      have a := (br q ⟨hq.1, hq.2.le⟩).1
      have b := (hz q ⟨hq.1.le, hq.2.le⟩).2
      have h1 := mul_le_mul_of_nonneg_left a (div_nonneg
        (mul_nonneg hw.le (D_nonneg (n := n) (k := k) hq.1.le hq.2.le)) hq.1.le)
      have h2 := mul_le_mul_of_nonneg_left b (dD_nonneg (n := n) (k := k) hq.1.le hq.2.le)
      rw [← mul_assoc, div_mul_cancel₀ _ hq.1.ne'] at h1
      simp only [integrand, G, R] at *
      linarith)
  rw [intervalIntegral.integral_sub (iv.const_mul lam) ig, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ii ie, intervalIntegral.integral_const_mul,
    integral_dD hk hkn, D_zero hk, mul_one] at h
  have hε : (n : ℝ) * ε = r - B := mul_div_cancel₀ _ hn.ne'
  rw [hf]
  dsimp only [B] at hε
  dsimp only [G] at h
  linarith [mul_le_mul_of_nonneg_left h hn.le]

#print axioms knownBound
#print axioms running_eq
end
end KnownBound
