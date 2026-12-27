import RobustMultiUnitAuctions.Noise

/-!
# Revenue of a standard mechanism when low values are noisy (first half of the proof of Lemma 4)

The high values follow the high component `erLaw s 0` of `F_{p,s}`. The low values follow a law `W` on
`[a,c]` with small atoms, where `c<s`.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a lam p s c δ : ℝ}

/-- The profile with values `h` on `J` and `l` elsewhere. -/
def mixJ (J : Finset (Fin n)) (h l : Fin n → ℝ) : Fin n → ℝ := fun m => if m ∈ J then h m else l m

theorem measurable_mixJ (J : Finset (Fin n)) :
    Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => mixJ J z.2 z.1 := by
  refine measurable_pi_lambda _ fun m => ?_
  unfold mixJ
  by_cases h : m ∈ J
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]; fun_prop

namespace Mechanism
variable (S : Mechanism n k a 1)

/-- `L_i` averaged over the high values. -/
noncomputable def Lbar (H : Measure ℝ) (i : Fin n) (c : ℝ) (J : Finset (Fin n)) (l : Fin n → ℝ) : ℝ :=
  ∫ h, S.xi (mixJ J h l) i c ∂(iid n H)

/-- The integrand beyond the leading term. -/
noncomputable def extra (W : Measure ℝ) (i : Fin n) (c C D : ℝ) (v : Fin n → ℝ) : ℝ :=
  ∫ t, S.xi v i c * (C * (if cntOn (Finset.univ.erase i) (Ioi t) v < k then 1 else 0) - D) ∂W

variable {S}

theorem extra_update (W : Measure ℝ) (i : Fin n) (c C D : ℝ) (v : Fin n → ℝ) (z : ℝ) :
    S.extra W i c C D (Function.update v i z) = S.extra W i c C D v := by
  classical
  unfold extra
  rw [S.xi_update]
  congr 1; ext t
  have : cntOn (Finset.univ.erase i) (Ioi t) (Function.update v i z) = cntOn (Finset.univ.erase i) (Ioi t) v := by
    unfold cntOn
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]

theorem measurable_extra (W : Measure ℝ) [IsProbabilityMeasure W] (i : Fin n) (c C D : ℝ) :
    Measurable fun v => S.extra W i c C D v := by
  unfold extra
  have h1 : Measurable fun z : (Fin n → ℝ) × ℝ => cntOn (Finset.univ.erase i) (Ioi z.2) z.1 :=
    (measurable_cntOn_Ioi (Finset.univ.erase i)).comp measurable_swap
  have h2 : Measurable fun z : (Fin n → ℝ) × ℝ => S.xi z.1 i c *
      (C * (if cntOn (Finset.univ.erase i) (Ioi z.2) z.1 < k then 1 else 0) - D) := by
    refine ((S.measurable_xi_left i c).comp measurable_fst).mul (((Measurable.ite ?_ measurable_const
      measurable_const).const_mul _).sub_const _)
    exact h1 (Set.finite_Iio k).measurableSet
  exact (h2.stronglyMeasurable.integral_prod_right').measurable

theorem abs_factor_le {C D : ℝ} (hC : C ∈ Set.Icc (0 : ℝ) 1) (hD : D ∈ Set.Icc (0 : ℝ) 1) (P : Prop) [Decidable P] :
    |C * (if P then 1 else 0) - D| ≤ 1 := by
  rw [abs_le]; split_ifs <;> constructor <;> linarith [hC.1, hC.2, hD.1, hD.2]

theorem abs_extra_le (W : Measure ℝ) [IsProbabilityMeasure W] {i : Fin n} {C D : ℝ} (hc : c ∈ Set.Icc a 1)
    (hC : C ∈ Set.Icc (0 : ℝ) 1) (hD : D ∈ Set.Icc (0 : ℝ) 1) {v : Fin n → ℝ} (hv : v ∈ box n a 1) :
    |S.extra W i c C D v| ≤ 1 := by
  unfold extra
  have := norm_integral_le_of_norm_le_const (μ := W) (C := 1) (f := fun t =>
    S.xi v i c * (C * (if cntOn (Finset.univ.erase i) (Ioi t) v < k then 1 else 0) - D))
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (S.abs_xi_le_one hv i hc) (abs_nonneg _) (abs_factor_le hC hD _))
  simpa using this

section revenue
variable {W : Measure ℝ} (ha0 : 0 ≤ a) (hac : a ≤ c) (hcs : c < s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hW : IsLaw a c W)
include ha0 hac hcs hs1 hp0 hp1 hW

theorem isLaw_H : IsLaw s 1 (erLaw s 0) :=
  isLaw_erLaw (ha0.trans_lt (hac.trans_lt hcs)) hs1 zero_lt_one (by unfold erU; linarith)

theorem isLaw_noise_H : IsLaw a 1 (noise p (erLaw s 0) W) := by
  have hH := isLaw_H ha0 hac hcs hs1 hp0 hp1 hW
  haveI := hH.prob
  haveI := hW.prob
  exact noise_isLaw hp0.le hp1 (hH.mono (hac.trans hcs.le) le_rfl) (hW.mono le_rfl (hcs.le.trans hs1))

theorem noise_atom_one : (noise p (erLaw s 0) W).real {1} = p * s := by
  have hH := isLaw_H ha0 hac hcs hs1 hp0 hp1 hW
  haveI := hH.prob
  haveI := hW.prob
  have hs0 := ha0.trans_lt (hac.trans_lt hcs)
  rw [noise_real hp0.le hp1 (measurableSet_singleton 1), erLaw_atom hs0 hs1 zero_lt_one]
  have : W.real {1} = 0 := by
    have hsub : ({1} : Set ℝ) ⊆ (Set.Icc a c)ᶜ := by rintro x rfl h; linarith [h.2]
    rw [measureReal_def, measure_mono_null hsub hW.supp]; simp
  rw [this]; ring

/-- Revenue from one buyer: the leading term counts sales to ones. -/
theorem pay_le (hS : S.IsStandard) (hk : 1 ≤ k) (hkn : k ≤ n) (ha1 : a ≤ 1) (i : Fin n) :
    ∫ v, (S.normalize ha1).p v i ∂(iid n (noise p (erLaw s 0) W)) ≤
      ∫ v, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (v i) * S.x v i ∂(iid n (noise p (erLaw s 0) W)) +
      ∫ v, S.extra W i c ((1 - p) * c) (p * (s - c)) v ∂(iid n (noise p (erLaw s 0) W)) := by
  have hH := isLaw_H ha0 hac hcs hs1 hp0 hp1 hW
  have hF := isLaw_noise_H ha0 hac hcs hs1 hp0 hp1 hW
  have hatom := noise_atom_one ha0 hac hcs hs1 hp0 hp1 hW
  haveI := hH.prob
  haveI := hW.prob
  haveI := hF.prob
  have hs0 := ha0.trans_lt (hac.trans_lt hcs)
  have hc1 : c ≤ 1 := hcs.le.trans hs1
  have eU : erU s 0 = s := by unfold erU; ring
  have h1I : (1 : ℝ) ∈ Set.Icc a 1 := ⟨ha1, le_rfl⟩
  have hcI : c ∈ Set.Icc a 1 := ⟨hac, hc1⟩
  have hC : (1 - p) * c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by linarith) (ha0.trans hac), mul_le_one₀ (by linarith) (ha0.trans hac) hc1⟩
  have hD : p * (s - c) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hp0.le (by linarith), mul_le_one₀ hp1 (by linarith) (by linarith [ha0.trans hac])⟩
  set F := noise p (erLaw s 0) W with hFdef
  have ix := S.integrable_xi_left hF i h1I
  have iex : Integrable (fun v => S.extra W i c ((1 - p) * c) (p * (s - c)) v) (iid n F) :=
    Integrable.of_bound (C := 1) (measurable_extra W i c _ _).aestronglyMeasurable
      (hF.ae_box.mono fun v hv => abs_extra_le W hcI hC hD hv)
  -- the leading term
  have h1 : ∫ v, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (v i) * S.x v i ∂(iid n F) =
      ∫ v, p * s * S.xi v i 1 ∂(iid n F) := by
    rw [integral_update F (S.integrable_ind_x hF i) i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [Function.update_self]
    have : ∀ t, ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) t * S.x (Function.update v i t) i =
        ({1} : Set ℝ).indicator (fun _ => S.xi v i 1) t := by
      intro t; by_cases h : t = 1
      · subst h; simp [xi]
      · simp [Set.indicator, h]
    simp_rw [this]
    rw [integral_indicator_const _ (measurableSet_singleton 1), hatom, smul_eq_mul]
  rw [h1, ← integral_add (ix.const_mul _) iex, integral_update F (S.integrable_normalize_p ha1 ha0 hF i) i]
  have mp := measurePreserving_update F i
  refine integral_mono_ae ((mp.integrable_comp_of_integrable
    (S.integrable_normalize_p ha1 ha0 hF i)).integral_prod_right) ((ix.const_mul _).add iex)
    (hF.ae_box.mono fun v hv => ?_)
  beta_reduce
  have hpay : ∀ t ∈ Set.Icc a 1, (S.normalize ha1).p (Function.update v i t) i =
      t * S.xi v i t - ∫ z in a..t, S.xi v i z := by
    intro t ht
    have := S.normalize_p ha1 (box_update hv i ht) i
    rw [Function.update_self, S.xi_update] at this
    exact this
  have hmp : Measurable fun t => (S.normalize ha1).p (Function.update v i t) i := by
    refine ((S.normalize ha1).meas_p i).comp (measurable_pi_lambda _ fun j => ?_)
    by_cases h : j = i
    · subst h; simpa using measurable_id
    · simp only [Function.update_of_ne h]; fun_prop
  have hbd : ∀ {μ : Measure ℝ}, IsLaw a 1 μ →
      Integrable (fun t => (S.normalize ha1).p (Function.update v i t) i) μ := fun {μ} hμ => by
    haveI := hμ.prob
    refine Integrable.of_bound (C := 1) hmp.aestronglyMeasurable (hμ.ae_mem.mono fun t ht => ?_)
    have := S.normalize_p_mem ha1 ha0 (box_update hv i ht) i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  have hH' := hH.mono (a' := a) (hac.trans hcs.le) le_rfl
  have hW' := hW.mono (b' := 1) le_rfl hc1
  rw [hFdef, integral_noise hp0.le hp1 (hbd hH') (hbd hW')]
  -- high draws
  have hhigh : ∫ t, (S.normalize ha1).p (Function.update v i t) i ∂(erLaw s 0) ≤
      s * S.xi v i 1 - (s - c) * S.xi v i c := by
    rw [integral_congr_ae (hH'.ae_mem.mono fun t ht => hpay t ht),
      identity_erLaw hs0 hs1 zero_lt_one (by rw [eU]; exact hac.trans hcs.le) (S.measurable_xi v i)
        (fun z hz => S.abs_xi_le_one hv i hz), eU]
    have hsI : s ∈ Set.Icc a 1 := ⟨hac.trans hcs.le, hs1⟩
    have i1 := S.xi_intervalIntegrable hv i ⟨le_rfl, ha1⟩ hcI
    have i2 := S.xi_intervalIntegrable hv i hcI hsI
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have h3 : 0 ≤ ∫ t in a..c, S.xi v i t := intervalIntegral.integral_nonneg hac fun t ht =>
      S.xi_nonneg hv i ⟨ht.1, ht.2.trans hc1⟩
    have h4 : (s - c) * S.xi v i c ≤ ∫ t in c..s, S.xi v i t := by
      have := intervalIntegral.integral_mono_on hcs.le (intervalIntegrable_const (c := S.xi v i c))
        i2 fun y hy => S.xi_mono hv i hcI ⟨hac.trans hy.1, hy.2.trans hs1⟩ hy.1
      simpa using this
    linarith
  -- low draws
  have hmc : Measurable fun t => (if cntOn (Finset.univ.erase i) (Ioi t) v < k then (1 : ℝ) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact ((measurable_cntOn_Ioi (Finset.univ.erase i)).comp (measurable_id.prodMk measurable_const :
      Measurable fun t : ℝ => (t, v))) (Set.finite_Iio k).measurableSet
  have hic : Integrable (fun t => (if cntOn (Finset.univ.erase i) (Ioi t) v < k then (1 : ℝ) else 0)) W :=
    Integrable.of_bound (C := 1) hmc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
      split_ifs <;> simp)
  have hlow : ∫ t, (S.normalize ha1).p (Function.update v i t) i ∂W ≤
      ∫ t, c * S.xi v i c * (if cntOn (Finset.univ.erase i) (Ioi t) v < k then (1 : ℝ) else 0) ∂W := by
    refine integral_mono_ae (hbd hW') (hic.const_mul _) (hW.ae_mem.mono fun t ht => ?_)
    beta_reduce
    have htI : t ∈ Set.Icc a 1 := ⟨ht.1, ht.2.trans hc1⟩
    rw [hpay t htI]
    have h3 : 0 ≤ ∫ z in a..t, S.xi v i z := intervalIntegral.integral_nonneg ht.1 fun z hz =>
      S.xi_nonneg hv i ⟨hz.1, hz.2.trans htI.2⟩
    have h4 := S.xi_mono hv i htI hcI ht.2
    have h5 := S.xi_nonneg hv i htI
    split_ifs with h
    · have : t * S.xi v i t ≤ c * S.xi v i c := mul_le_mul ht.2 h4 h5 (ha0.trans hac)
      linarith
    · have : S.xi v i t = 0 := by
        refine hS _ (box_update hv i htI) i ?_
        rw [Function.update_self, lt_ordStat_iff _ hk hkn]
        push Not at h
        refine h.trans ?_
        classical
        unfold cntOn cnt
        refine Finset.card_le_card fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj.1)]; exact hj.2
      rw [this]; simp only [mul_zero]; linarith
  have h5 := mul_le_mul_of_nonneg_left hhigh hp0.le
  have h6 := mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ 1 - p)
  unfold extra
  rw [integral_const_mul, integral_sub (hic.const_mul _) (integrable_const _), integral_const_mul]
  rw [integral_const_mul] at h6
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith

/-- Counting rivals above a low bid when the buyers in `J` are high. -/
theorem cntOn_mixJ {J : Finset (Fin n)} {i : Fin n} (hiJ : i ∉ J) {h l : Fin n → ℝ} {t : ℝ}
    (hh : ∀ m, t < h m) : cntOn (Finset.univ.erase i) (Ioi t) (mixJ J h l) =
      #J + cntOn (Jᶜ.erase i) (Ioi t) l := by
  classical
  unfold cntOn mixJ
  have e : (Finset.univ.erase i).filter (fun j => (if j ∈ J then h j else l j) ∈ Ioi t) =
      J ∪ (Jᶜ.erase i).filter fun j => l j ∈ Ioi t := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_compl]
    by_cases hj : j ∈ J
    · simp only [hj, if_true, true_or, iff_true]
      exact ⟨fun h2 => hiJ (h2 ▸ hj), hh j⟩
    · simp [hj]
  have hdis : Disjoint J ((Jᶜ.erase i).filter fun j => l j ∈ Ioi t) := by
    rw [Finset.disjoint_left]
    intro j hj h2
    simp [hj] at h2
  have e2 := congrArg Finset.card e
  rw [Finset.card_union_of_disjoint hdis] at e2
  convert e2

theorem mixJ_mem {J : Finset (Fin n)} {h l : Fin n → ℝ} (hh : h ∈ box n s 1) (hl : l ∈ box n a c) :
    mixJ J h l ∈ box n a 1 := by
  intro m
  unfold mixJ
  split_ifs
  · exact ⟨hac.trans (hcs.le.trans (hh m).1), (hh m).2⟩
  · exact ⟨(hl m).1, (hl m).2.trans (hcs.le.trans hs1)⟩

theorem measurable_Lbar (H : Measure ℝ) [IsProbabilityMeasure H] (i : Fin n) (J : Finset (Fin n)) :
    Measurable (S.Lbar H i c J) := by
  unfold Lbar
  exact ((S.measurable_xi_left i c).comp (measurable_mixJ J)).stronglyMeasurable.integral_prod_right'.measurable

theorem Lbar_mem (i : Fin n) (J : Finset (Fin n)) {l : Fin n → ℝ} (hl : l ∈ box n a c) :
    S.Lbar (erLaw s 0) i c J l ∈ Set.Icc (0 : ℝ) 1 := by
  have hH := isLaw_H ha0 hac hcs hs1 hp0 hp1 hW
  haveI := hH.prob
  have hcI : c ∈ Set.Icc a 1 := ⟨hac, hcs.le.trans hs1⟩
  have hm : ∀ᵐ h ∂(iid n (erLaw s 0)), mixJ J h l ∈ box n a 1 := hH.ae_box.mono fun h hh =>
    mixJ_mem ha0 hac hcs hs1 hp0 hp1 hW hh hl
  constructor
  · exact integral_nonneg_of_ae (hm.mono fun h hh => S.xi_nonneg hh i hcI)
  · have := norm_integral_le_of_norm_le_const (μ := iid n (erLaw s 0)) (C := 1)
      (f := fun h => S.xi (mixJ J h l) i c) (hm.mono fun h hh => S.abs_xi_le_one hh i hcI)
    simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this

theorem Lbar_update (H : Measure ℝ) (i : Fin n) {J : Finset (Fin n)} (hiJ : i ∉ J) (l : Fin n → ℝ) (z : ℝ) :
    S.Lbar H i c J (Function.update l i z) = S.Lbar H i c J l := by
  unfold Lbar
  congr 1; ext h
  have : mixJ J h (Function.update l i z) = Function.update (mixJ J h l) i z := by
    ext m
    unfold mixJ
    by_cases hm : m = i
    · subst hm; simp [hiJ]
    · simp [Function.update_of_ne hm]
  rw [this, S.xi_update]

/-- With at least `k` high rivals a low bid is never eligible. -/
theorem extra_high (hS : S.IsStandard) (hk : 1 ≤ k) (hkn : k ≤ n) (C D : ℝ) {i : Fin n}
    {J : Finset (Fin n)} (hiJ : i ∉ J) (hJ : k ≤ #J) {h l : Fin n → ℝ} (hh : h ∈ box n s 1)
    (hl : l ∈ box n a c) : S.extra W i c C D (mixJ J h l) = 0 := by
  classical
  have : S.xi (mixJ J h l) i c = 0 := by
    refine hS _ (box_update (mixJ_mem ha0 hac hcs hs1 hp0 hp1 hW hh hl) i ⟨hac, hcs.le.trans hs1⟩) i ?_
    rw [Function.update_self, lt_ordStat_iff _ hk hkn]
    refine hJ.trans ?_
    unfold cnt
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Function.update_of_ne fun h2 : j = i => hiJ (h2 ▸ hj)]
    unfold mixJ; rw [if_pos hj]; exact hcs.trans_le (hh j).1
  unfold extra; simp [this]

/-- The contribution when exactly the rivals in `J` are high, `#J<k`. -/
theorem extra_low {C D : ℝ} (hC : C ∈ Set.Icc (0 : ℝ) 1) (hD : D ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ x, W.real {x} ≤ δ) {i : Fin n} {J : Finset (Fin n)} (hiJ : i ∉ J) (hJ : #J < k) {l₀ : ℝ}
    (hl₀ : l₀ ∈ Set.Icc (0 : ℝ) 1)
    (hmono : ∀ᵐ l ∂(iid n W), Function.Injective l → |S.Lbar (erLaw s 0) i c J l - l₀| ≤ δ) :
    ∫ l, ∫ h, S.extra W i c C D (mixJ J h l) ∂(iid n (erLaw s 0)) ∂(iid n W) ≤
      l₀ * (C * ((k - #J) / (n - #J)) - D) + (δ + 2 * ((n : ℝ) ^ 2 * δ)) := by
  classical
  have hH := isLaw_H ha0 hac hcs hs1 hp0 hp1 hW
  haveI := hH.prob
  haveI := hW.prob
  have hδ0 : 0 ≤ δ := measureReal_nonneg.trans (hδ 0)
  set U := Jᶜ
  have hiU : i ∈ U := Finset.mem_compl.2 hiJ
  have hcard : #U = n - #J := by rw [Finset.card_compl, Fintype.card_fin]
  have hJn : #J < n := by
    have := Finset.card_pos.2 ⟨i, hiU⟩; omega
  set E : (Fin n → ℝ) → ℝ := fun l => C * (if cntOn U (Ioi (l i)) l < k - #J then 1 else 0) - D
  set f : (Fin n → ℝ) → ℝ := fun l => S.Lbar (erLaw s 0) i c J l * E l
  have hmE : Measurable E := by
    refine ((Measurable.ite ?_ measurable_const measurable_const).const_mul _).sub_const _
    exact (measurable_cntOn_self U i) (Set.finite_Iio _).measurableSet
  have hEb : ∀ l, |E l| ≤ 1 := fun l => abs_factor_le hC hD _
  have hmL := measurable_Lbar (S := S) ha0 hac hcs hs1 hp0 hp1 hW (erLaw s 0) i J
  have hif : Integrable f (iid n W) := by
    refine Integrable.of_bound (C := 1) (hmL.mul hmE).aestronglyMeasurable (hW.ae_box.mono fun l hl => ?_)
    have := Lbar_mem (S := S) ha0 hac hcs hs1 hp0 hp1 hW i J hl
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this.1]
    exact mul_le_one₀ this.2 (abs_nonneg _) (hEb l)
  have e1 : ∫ l, ∫ h, S.extra W i c C D (mixJ J h l) ∂(iid n (erLaw s 0)) ∂(iid n W) = ∫ l, f l ∂(iid n W) := by
    rw [integral_update W hif i]
    refine integral_congr_ae (hW.ae_box.mono fun l hl => ?_)
    beta_reduce
    have e2 : ∀ t, f (Function.update l i t) = S.Lbar (erLaw s 0) i c J l *
        (C * (if #J + cntOn (U.erase i) (Ioi t) l < k then 1 else 0) - D) := by
      intro t
      simp only [f, E]
      rw [Lbar_update ha0 hac hcs hs1 hp0 hp1 hW _ i hiJ, Function.update_self]
      have : cntOn U (Ioi t) (Function.update l i t) = cntOn (U.erase i) (Ioi t) l := by
        unfold cntOn
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [this]
      have e3 : cntOn (U.erase i) (Ioi t) l < k - #J ↔ #J + cntOn (U.erase i) (Ioi t) l < k := by omega
      simp only [e3]
    simp_rw [e2]
    rw [integral_const_mul]
    unfold Lbar
    rw [← integral_mul_const]
    refine integral_congr_ae (hH.ae_box.mono fun h hh => ?_)
    unfold extra
    beta_reduce
    rw [integral_const_mul]
    congr 1
    refine integral_congr_ae (hW.ae_mem.mono fun t ht => ?_)
    beta_reduce
    rw [cntOn_mixJ ha0 hac hcs hs1 hp0 hp1 hW hiJ fun m => ht.2.trans_lt (hcs.trans_le (hh m).1)]
  rw [e1]
  have hInj := (measurableSet_injective W hδ (n := n)).compl
  have hiE : Integrable E (iid n W) := Integrable.of_bound (C := 1) hmE.aestronglyMeasurable
    (Filter.Eventually.of_forall hEb)
  have h1 : ∫ l, f l ∂(iid n W) ≤ ∫ l, (l₀ * E l + (δ +
      {l : Fin n → ℝ | Function.Injective l}ᶜ.indicator (fun _ => (1 : ℝ)) l)) ∂(iid n W) := by
    refine integral_mono_ae hif ((hiE.const_mul _).add ((integrable_const _).add
      ((integrable_const _).indicator hInj))) ?_
    filter_upwards [hmono, hW.ae_box] with l hl1 hl2
    have h3 := Lbar_mem (S := S) ha0 hac hcs hs1 hp0 hp1 hW i J hl2
    have h4 := hEb l
    have h5 : S.Lbar (erLaw s 0) i c J l * E l - l₀ * E l ≤ |S.Lbar (erLaw s 0) i c J l - l₀| := by
      rw [← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h4
    change S.Lbar (erLaw s 0) i c J l * E l ≤ _
    by_cases hin : Function.Injective l
    · have h2 : l ∉ {l : Fin n → ℝ | Function.Injective l}ᶜ := fun h => h hin
      rw [Set.indicator_of_notMem h2]
      linarith [hl1 hin]
    · have h2 : l ∈ {l : Fin n → ℝ | Function.Injective l}ᶜ := hin
      rw [Set.indicator_of_mem h2]
      have : |S.Lbar (erLaw s 0) i c J l - l₀| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [h3.1, h3.2, hl₀.1, hl₀.2]
      linarith
  refine h1.trans ?_
  have hmS : MeasurableSet {l : Fin n → ℝ | cntOn U (Ioi (l i)) l < k - #J} :=
    (measurable_cntOn_self U i) (Set.finite_Iio _).measurableSet
  have e3 : ∫ l, E l ∂(iid n W) = C * (iid n W).real {l | cntOn U (Ioi (l i)) l < k - #J} - D := by
    have : E = fun l => C * {l : Fin n → ℝ | cntOn U (Ioi (l i)) l < k - #J}.indicator (fun _ => (1 : ℝ)) l - D := by
      ext l; simp only [E, Set.indicator, Set.mem_setOf_eq]
    rw [this, integral_sub (((integrable_const _).indicator hmS).const_mul _) (integrable_const _),
      integral_const_mul, integral_indicator_const _ hmS]
    simp
  have iG : Integrable (fun l : Fin n → ℝ => δ +
      {l : Fin n → ℝ | Function.Injective l}ᶜ.indicator (fun _ => (1 : ℝ)) l) (iid n W) :=
    (integrable_const _).add ((integrable_const _).indicator hInj)
  rw [integral_add (hiE.const_mul l₀) iG,
    integral_const_mul, e3, integral_add (integrable_const _) ((integrable_const _).indicator hInj),
    integral_indicator_const _ hInj]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  have h6 := prob_eligible W hδ U hiU (k - #J)
  have h7 := prob_collision (n := n) W hδ
  have h7' : (iid n W).real {l : Fin n → ℝ | Function.Injective l}ᶜ ≤ (n : ℝ) ^ 2 * δ := h7
  rw [hcard, Nat.cast_sub hJ.le, Nat.cast_sub hJn.le] at h6
  have h8 : 0 ≤ (n : ℝ) ^ 2 * δ := by positivity
  have h9 : l₀ * C * (iid n W).real {l | cntOn U (Ioi (l i)) l < k - #J} ≤
      l₀ * C * (((k : ℝ) - #J) / (n - #J)) + (n : ℝ) ^ 2 * δ := by
    have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hl₀.1 hC.1)
    have h10 : l₀ * C ≤ 1 := mul_le_one₀ hl₀.2 hC.1 hC.2
    nlinarith
  linarith

end revenue

end Mechanism

end RMUA
