import RobustMultiUnitAuctions.Ramsey
import RobustMultiUnitAuctions.LowBids

/-!
# Lemma 4: perturbing low bids
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a lam p s c δ : ℝ}

/-! ### A support on which rival low bids carry no information beyond their order -/

/-- The uniform law on the points `z a`, `a∈T`. -/
noncomputable def unif (T : Finset ℕ) (z : ℕ → ℝ) : Measure ℝ :=
  (#T : ENNReal)⁻¹ • ∑ a ∈ T, Measure.dirac (z a)

section unif
variable {T : Finset ℕ} {z : ℕ → ℝ} (hT : T.Nonempty)
include hT

theorem unif_apply (S : Set ℝ) (hS : MeasurableSet S) :
    unif T z S = (#T : ENNReal)⁻¹ * ∑ a ∈ T, S.indicator 1 (z a) := by
  unfold unif
  rw [Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Measure.dirac_apply' _ hS

theorem unif_prob : IsProbabilityMeasure (unif T z) := ⟨by
  rw [unif_apply hT _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ENNReal.inv_mul_cancel ?_ (by simp)
  exact_mod_cast (Finset.card_pos.2 hT).ne'⟩

theorem unif_ae : ∀ᵐ t ∂(unif T z), ∃ a ∈ T, t = z a := by
  have hm : MeasurableSet {t : ℝ | ∃ a ∈ T, t = z a} := by
    have : {t : ℝ | ∃ a ∈ T, t = z a} = ↑(T.image z) := by
      ext t; simp [eq_comm]
    rw [this]; exact (T.image z).measurableSet
  rw [ae_iff]
  change unif T z {t : ℝ | ∃ a ∈ T, t = z a}ᶜ = 0
  rw [unif_apply hT _ hm.compl]
  rw [Finset.sum_eq_zero, mul_zero]
  intro a ha
  have h1 : z a ∉ {t : ℝ | ∃ a ∈ T, t = z a}ᶜ := fun h => h ⟨a, ha, rfl⟩
  exact Set.indicator_of_notMem h1 _

theorem unif_atom (hz : Function.Injective z) (x : ℝ) : (unif T z).real {x} ≤ 1 / #T := by
  have h1 : ∑ a ∈ T, ({x} : Set ℝ).indicator (1 : ℝ → ENNReal) (z a) ≤ 1 := by
    have : ∑ a ∈ T, ({x} : Set ℝ).indicator (1 : ℝ → ENNReal) (z a) =
        (#(T.filter fun a => z a = x) : ENNReal) := by
      simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply]
      rw [← Finset.sum_filter]; simp
    rw [this]
    have h2 : #(T.filter fun a => z a = x) ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      exact hz ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    exact_mod_cast h2
  have hT0 : (0 : ℝ) < #T := by exact_mod_cast Finset.card_pos.2 hT
  rw [measureReal_def, unif_apply hT _ (measurableSet_singleton x)]
  calc _ ≤ ((#T : ENNReal)⁻¹).toReal := by
        refine ENNReal.toReal_mono ?_ (mul_le_of_le_one_right (zero_le _) h1)
        rw [ENNReal.inv_ne_top]; exact_mod_cast (Finset.card_pos.2 hT).ne'
    _ = 1 / #T := by rw [ENNReal.toReal_inv]; simp

end unif

namespace Mechanism
variable {S : Mechanism n k a 1}

/-- Permuting low rivals does not change the averaged allocation of a symmetric mechanism. -/
theorem Lbar_perm (hsym : ∀ (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) i, S.x (v ∘ σ) i = S.x v (σ i))
    (H : Measure ℝ) (i : Fin n) (J : Finset (Fin n)) (l : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (hi : π i = i) (hJ : ∀ m ∈ J, π m = m) : S.Lbar H i c J (l ∘ π) = S.Lbar H i c J l := by
  unfold Lbar
  congr 1; ext h
  have e1 : mixJ J h (l ∘ π) = mixJ J h l ∘ π := by
    ext m
    unfold mixJ
    by_cases hm : m ∈ J
    · simp [hm, hJ m hm]
    · have : π m ∉ J := fun h2 => hm (by
        have := π.injective (hJ _ h2); rwa [this] at h2)
      simp [hm, this]
  have e2 : π.symm i = i := by rw [Equiv.symm_apply_eq, hi]
  unfold xi
  have e3 := update_perm (mixJ J h l) π i c
  rw [e2] at e3
  rw [e1, ← e3, hsym, hi]

/-- For a symmetric mechanism the averaged allocation depends only on the set of low rival bids. -/
theorem Lbar_congr (hsym : ∀ (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) i, S.x (v ∘ σ) i = S.x v (σ i))
    (H : Measure ℝ) (i : Fin n) (J : Finset (Fin n)) (l l' : Fin n → ℝ)
    (h1 : Set.InjOn l' ↑(insert i J)ᶜ)
    (h2 : ∀ m ∈ (insert i J)ᶜ, ∃ m' ∈ (insert i J)ᶜ, l m' = l' m) :
    S.Lbar H i c J l' = S.Lbar H i c J l := by
  classical
  set K := (insert i J)ᶜ
  choose! f hf1 hf2 using h2
  let g : {m // m ∈ K} → {m // m ∈ K} := fun m => ⟨f m, hf1 m m.2⟩
  have hg : Function.Injective g := by
    intro m m' h
    have h3 : f m = f m' := congrArg Subtype.val h
    exact Subtype.ext (h1 m.2 m'.2 (by rw [← hf2 m m.2, ← hf2 m' m'.2, h3]))
  let e : Equiv.Perm {m // m ∈ K} := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  let π : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype e
  have hπ1 : ∀ m ∈ K, π m = f m := fun m hm => Equiv.Perm.ofSubtype_apply_of_mem e hm
  have hπ2 : ∀ m ∉ K, π m = m := fun m hm => Equiv.Perm.ofSubtype_apply_of_not_mem e hm
  have hiK : i ∉ K := by simp [K]
  have hJK : ∀ m ∈ J, m ∉ K := fun m hm => by simp [K, hm]
  rw [← Lbar_perm hsym H i J l π (hπ2 i hiK) fun m hm => hπ2 m (hJK m hm)]
  unfold Lbar
  congr 1; ext h
  have : mixJ J h l' = Function.update (mixJ J h (l ∘ π)) i (mixJ J h l' i) := by
    ext m
    by_cases hm : m = i
    · subst hm; simp
    · rw [Function.update_of_ne hm]
      unfold mixJ
      by_cases hmJ : m ∈ J
      · simp [hmJ]
      · have hmK : m ∈ K := by simp [K, hm, hmJ]
        simp only [hmJ, if_false, Function.comp_apply]
        rw [hπ1 m hmK, hf2 m hmK]
  rw [this, S.xi_update]

/-- **The selection argument.** For every symmetric mechanism and every tolerance there is a law with small
atoms on `(a,c)` against which the averaged allocation is almost constant in the low rival bids. -/
theorem exists_low_law (hsym : ∀ (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) i, S.x (v ∘ σ) i = S.x v (σ i))
    (H : Measure ℝ) (hac : a < c) (hL : ∀ i J, ∀ l ∈ box n a c, S.Lbar H i c J l ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 < δ) : ∃ W : Measure ℝ, IsLaw a c W ∧ (∀ x, W.real {x} ≤ δ) ∧
      ∀ (i : Fin n) (J : Finset (Fin n)), ∃ l₀ ∈ Set.Icc (0 : ℝ) 1,
        ∀ᵐ l ∂(iid n W), Function.Injective l → |S.Lbar H i c J l - l₀| ≤ δ := by
  classical
  -- countably many points in `(a,c)`
  let z : ℕ → ℝ := fun e => a + (c - a) / (e + 2)
  have hcd : 0 < c - a := sub_pos.2 hac
  have hz : Function.Injective z := by
    intro e b hab
    have h1 : (c - a) / ((e : ℝ) + 2) = (c - a) / ((b : ℝ) + 2) := by simpa [z] using hab
    have ha : (0 : ℝ) < (e : ℝ) + 2 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    rw [div_eq_div_iff ha.ne' hb.ne'] at h1
    have := mul_left_cancel₀ hcd.ne' h1
    exact_mod_cast (by linarith : (e : ℝ) = b)
  have hzI : ∀ e, z e ∈ Set.Icc a c := fun e => by
    have ha : (0 : ℝ) < (e : ℝ) + 2 := by positivity
    refine ⟨le_add_of_nonneg_right (div_nonneg hcd.le ha.le), ?_⟩
    have : (c - a) / ((e : ℝ) + 2) ≤ c - a := div_le_self hcd.le (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
    simp only [z]; linarith
  -- the averaged allocation as a function of the set of low rival bids
  let K : Fin n × Finset (Fin n) → Finset (Fin n) := fun q => (insert q.1 q.2)ᶜ
  let g : Fin n × Finset (Fin n) → Finset ℕ → ℝ := fun q T =>
    if h : ∃ u : Fin n → ℕ, Set.InjOn u ↑(K q) ∧ (K q).image u = T then
      S.Lbar H q.1 c q.2 (z ∘ h.choose) else 0
  have hg : ∀ (q : Fin n × Finset (Fin n)) (u : Fin n → ℕ), Set.InjOn u ↑(K q) →
      S.Lbar H q.1 c q.2 (z ∘ u) = g q ((K q).image u) := by
    intro q u hu
    have hex : ∃ u' : Fin n → ℕ, Set.InjOn u' ↑(K q) ∧ (K q).image u' = (K q).image u := ⟨u, hu, rfl⟩
    simp only [g]
    rw [dif_pos hex]
    refine Lbar_congr hsym H q.1 q.2 _ _ (hz.comp_injOn hu) fun m hm => ?_
    have h1 : u m ∈ (K q).image hex.choose := by
      rw [hex.choose_spec.2]; exact Finset.mem_image_of_mem u hm
    obtain ⟨m', hm', he⟩ := Finset.mem_image.1 h1
    exact ⟨m', hm', by simp [he]⟩
  have hg01 : ∀ q T, g q T ∈ Set.Icc (0 : ℝ) 1 := by
    intro q T
    simp only [g]
    split_ifs with h
    · exact hL _ _ _ fun m => hzI _
    · exact ⟨le_rfl, zero_le_one⟩
  -- colors: rounded values
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM0 : (0 : ℝ) < M := (one_div_pos.2 hδ).trans hM
  have hMδ : 1 / (M : ℝ) ≤ δ := by rw [div_le_comm₀ hM0 hδ]; exact hM.le
  let col : Finset ℕ → (Fin n × Finset (Fin n) → Fin (M + 1)) := fun T q =>
    ⟨⌊M * g q T⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
      (mul_le_of_le_one_right hM0.le (hg01 q T).2))⟩
  obtain ⟨B, hB, hcol⟩ := ramsey_all col (n + 1)
  obtain ⟨T, hTB, hTc⟩ := hB.exists_subset_card_eq M
  have hMn : 0 < M := by exact_mod_cast hM0
  have hT : T.Nonempty := Finset.card_pos.1 (by omega)
  have hprob := unif_prob (z := z) hT
  have hae := unif_ae (z := z) hT
  refine ⟨unif T z, ⟨hprob, ?_⟩, fun x => (unif_atom hT hz x).trans (by rw [hTc]; exact hMδ), fun i J => ?_⟩
  · refine measure_mono_null ?_ (ae_iff.1 hae)
    rintro t ht ⟨e, -, rfl⟩
    exact ht (hzI e)
  obtain ⟨x, hx⟩ := hcol #(K (i, J)) (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp)))
  refine ⟨(x (i, J) : ℕ) / M, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one hM0]; exact_mod_cast Nat.lt_succ_iff.1 (x (i, J)).2
  have hall : ∀ᵐ l ∂(iid n (unif T z)), ∀ m, ∃ e ∈ T, l m = z e := ae_all_iff.2 fun m =>
    (measurePreserving_eval (fun _ : Fin n => unif T z) m).quasiMeasurePreserving.ae hae
  filter_upwards [hall] with l hl hinj
  choose u hu1 hu2 using hl
  have hlu : l = z ∘ u := funext hu2
  have hui : Function.Injective u := fun e b hab => hinj (by rw [hu2 e, hu2 b, hab])
  have h1 := hx ((K (i, J)).image u) (fun e ha => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    exact hTB (hu1 m)) (Finset.card_image_of_injective _ hui)
  have h2 : ⌊M * g (i, J) ((K (i, J)).image u)⌋₊ = (x (i, J) : ℕ) :=
    congrArg Fin.val (congrFun h1 (i, J))
  rw [hlu, hg (i, J) u hui.injOn, ← h2]
  set y := g (i, J) ((K (i, J)).image u)
  have hy := hg01 (i, J) ((K (i, J)).image u)
  have h3 := Nat.floor_le (mul_nonneg hM0.le hy.1)
  have h4 := Nat.lt_floor_add_one (M * y)
  refine le_trans ?_ hMδ
  have h5 : y - (⌊M * y⌋₊ : ℝ) / M = (M * y - ⌊M * y⌋₊) / M := by field_simp
  rw [h5, abs_div, abs_of_pos hM0]
  refine div_le_div_of_nonneg_right ?_ hM0.le
  rw [abs_le]; constructor <;> linarith

end Mechanism

/-! ### The lower bound -/

theorem A_monotoneOn (hk : 1 ≤ k) : MonotoneOn (A n k) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_A.continuousOn
    (fun q _ => (hasDerivAt_A q).differentiableAt.differentiableWithinAt) fun q hq => ?_
  rw [interior_Icc] at hq
  rw [(hasDerivAt_A q).deriv]
  exact mul_nonneg (Nat.cast_nonneg n) (D_pos hk hq.1.le hq.2).le

/-- The right side of (D-2). -/
noncomputable def stdLower (n k : ℕ) (lam a p s : ℝ) : ℝ :=
  lam * Wd n k a (p * s) p - A n k (p * s) -
    n * ∑ j ∈ range k, binP (n - 1) j p * max (a * gj n k j p - p * s) 0

/-- Revenue of a symmetric standard mechanism against one well-chosen i.i.d. law. -/
theorem revR_noise_le (hk : 1 ≤ k) (hkn : k ≤ n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hac : a < c) (hcs : c < s) (hs1 : s ≤ 1) (hδ : 0 < δ) {S : Mechanism n k a 1} (hS : S.IsStandard)
    (hsym : ∀ (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) i, S.x (v ∘ σ) i = S.x v (σ i)) :
    ∃ W : Measure ℝ, IsLaw a c W ∧ S.revR ha1 (noise p (erLaw s 0) W) ≤ A n k (p * s) +
      n * ∑ j ∈ range k, binP (n - 1) j p * max (a * gj n k j p - p * s) 0 +
      n * ((c - a) + (δ + 2 * ((n : ℝ) ^ 2 * δ))) := by
  classical
  have hn1 : 1 ≤ n := hk.trans hkn
  have hdir := isLaw_dirac (a := a) (b := c) (t := a) ⟨le_rfl, hac.le⟩
  obtain ⟨W, hW, hat, hmono⟩ := Mechanism.exists_low_law hsym (erLaw s 0) hac
    (fun i J l hl => Mechanism.Lbar_mem ha0 hac.le hcs hs1 hp0 hp1 hdir i J hl) hδ
  refine ⟨W, hW, ?_⟩
  have hH := Mechanism.isLaw_H ha0 hac.le hcs hs1 hp0 hp1 hW
  have hF := Mechanism.isLaw_noise_H ha0 hac.le hcs hs1 hp0 hp1 hW
  haveI := hH.prob
  haveI := hW.prob
  haveI := hF.prob
  haveI hcoin : IsProbabilityMeasure (coin p) := noise_prob hp0.le hp1
  have hc1 : c ≤ 1 := hcs.le.trans hs1
  have hcI : c ∈ Set.Icc a 1 := ⟨hac.le, hc1⟩
  have hc0 : 0 ≤ c := ha0.trans hac.le
  have hC : (1 - p) * c ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg (by linarith) hc0, mul_le_one₀ (by linarith) hc0 hc1⟩
  have hD : p * (s - c) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hp0.le (by linarith), mul_le_one₀ hp1 (by linarith) (by linarith)⟩
  set err := (c - a) + (δ + 2 * ((n : ℝ) ^ 2 * δ))
  have herr : 0 ≤ err := by have : 0 < c - a := sub_pos.2 hac; positivity
  set Φ : ℕ → ℝ := fun j => if j < k then max (a * gj n k j p - p * s) 0 + err else 0
  -- one buyer
  have hone : ∀ i : Fin n, ∫ v, S.extra W i c ((1 - p) * c) (p * (s - c)) v ∂(iid n (noise p (erLaw s 0) W)) ≤
      ∑ j ∈ range k, binP (n - 1) j p * max (a * gj n k j p - p * s) 0 + err := by
    intro i
    have iex : Integrable (fun v => S.extra W i c ((1 - p) * c) (p * (s - c)) v) (iid n (noise p (erLaw s 0) W)) :=
      Integrable.of_bound (C := 1) (Mechanism.measurable_extra W i c _ _).aestronglyMeasurable
        (hF.ae_box.mono fun v hv => Mechanism.abs_extra_le W hcI hC hD hv)
    obtain ⟨e1, i1⟩ := integral_iid_noise hp0.le hp1 iex
    rw [e1]
    have hbound : ∀ τ : Fin n → ℝ, ∫ l, ∫ h, S.extra W i c ((1 - p) * c) (p * (s - c))
        (fun m => if τ m = 1 then h m else l m) ∂(iid n (erLaw s 0)) ∂(iid n W) ≤
        Φ (cntOn (Finset.univ.erase i) {1} τ) := by
      intro τ
      set J := (Finset.univ.erase i).filter fun m => τ m ∈ ({1} : Set ℝ)
      have hiJ : i ∉ J := by simp [J]
      have hcJ : cntOn (Finset.univ.erase i) {1} τ = #J := by unfold cntOn; congr
      have e2 : ∀ h l : Fin n → ℝ, S.extra W i c ((1 - p) * c) (p * (s - c))
          (fun m => if τ m = 1 then h m else l m) = S.extra W i c ((1 - p) * c) (p * (s - c)) (mixJ J h l) := by
        intro h l
        rw [← Mechanism.extra_update W i c _ _ (mixJ J h l) (if τ i = 1 then h i else l i)]
        congr 1
        ext m
        by_cases hm : m = i
        · subst hm; simp
        · rw [Function.update_of_ne hm]; unfold mixJ; simp [J, hm]
      simp_rw [e2]
      rw [hcJ]
      simp only [Φ]
      split_ifs with hJ
      · obtain ⟨l₀, hl₀, hl⟩ := hmono i J
        refine (Mechanism.extra_low ha0 hac.le hcs hs1 hp0 hp1 hW hC hD hat hiJ hJ hl₀ hl).trans ?_
        have hr : ((k : ℝ) - #J) / (n - #J) ∈ Set.Icc (0 : ℝ) 1 := by
          have h1 : (#J : ℝ) < k := by exact_mod_cast hJ
          have h2 : (k : ℝ) ≤ n := by exact_mod_cast hkn
          exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
        have h3 : (1 - p) * c * (((k : ℝ) - #J) / (n - #J)) - p * (s - c) ≤ a * gj n k #J p - p * s + (c - a) := by
          unfold gj
          have h4 : (1 - p) * (c - a) * (((k : ℝ) - #J) / (n - #J)) ≤ (1 - p) * (c - a) :=
            mul_le_of_le_one_right (mul_nonneg (by linarith) (by linarith)) hr.2
          nlinarith
        have h5 : l₀ * ((1 - p) * c * (((k : ℝ) - #J) / (n - #J)) - p * (s - c)) ≤
            max (a * gj n k #J p - p * s) 0 + (c - a) := by
          have h6 := le_max_left (a * gj n k #J p - p * s) 0
          have h7 := le_max_right (a * gj n k #J p - p * s) 0
          calc _ ≤ l₀ * (max (a * gj n k #J p - p * s) 0 + (c - a)) :=
                mul_le_mul_of_nonneg_left (by linarith) hl₀.1
            _ ≤ _ := mul_le_of_le_one_left (by linarith) hl₀.2
        simp only [err]; linarith
      · refine le_of_eq ?_
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hW.ae_box.mono fun l hl => ?_)]
        · simp
        · beta_reduce
          rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hH.ae_box.mono fun h hh => ?_)]
          · simp
          · exact Mechanism.extra_high ha0 hac.le hcs hs1 hp0 hp1 hW hS hk hkn _ _ hiJ (not_lt.1 hJ) hh hl
    have hcoin1 : (coin p).real {1} = p := by
      unfold coin
      rw [noise_real hp0.le hp1 (measurableSet_singleton 1), measureReal_def, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_singleton 1), Measure.dirac_apply' _ (measurableSet_singleton 1)]
      simp
    have hint : Integrable (fun τ : Fin n → ℝ => Φ (cntOn (Finset.univ.erase i) {1} τ)) (iid n (coin p)) := by
      refine Integrable.of_bound (C := ∑ j ∈ range (n + 1), |Φ j|)
        ((measurable_from_top (f := Φ)).comp (measurable_cntOn _ (measurableSet_singleton 1))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun τ => ?_)
      rw [Real.norm_eq_abs]
      refine Finset.single_le_sum (f := fun j => |Φ j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 ?_)
      have := cntOn_le (Finset.univ.erase i) {1} τ
      have h2 := Finset.card_le_univ (Finset.univ.erase i)
      simp only [Fintype.card_fin] at h2; omega
    refine (integral_mono i1 hint hbound).trans ?_
    rw [integral_cntOn (coin p) (Finset.univ.erase i) (measurableSet_singleton 1) Φ, hcoin1,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    unfold binE
    have hnn : ∀ j, 0 ≤ binP (n - 1) j p := fun j => binP_nonneg hp0.le hp1
    have hsplit : ∀ j ∈ range (n - 1 + 1), Φ j * binP (n - 1) j p ≤
        (if j < k then binP (n - 1) j p * max (a * gj n k j p - p * s) 0 else 0) + err * binP (n - 1) j p := by
      intro j _
      simp only [Φ]
      split_ifs
      · linarith
      · have := mul_nonneg herr (hnn j); linarith
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_binP, mul_one, ← Finset.sum_filter]
    have : (range (n - 1 + 1)).filter (fun j => j < k) = range k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this]
  -- all buyers
  unfold Mechanism.revR
  rw [integral_finset_sum _ fun i _ => S.integrable_normalize_p ha1 ha0 hF i]
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (Mechanism.pay_le ha0 hac.le hcs hs1 hp0 hp1 hW hS hk hkn ha1 i).trans (add_le_add_right (hone i) _)
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, ← integral_finset_sum _ fun i _ => S.integrable_ind_x hF i]
  have h2 := S.salesOne_le hF
  rw [Mechanism.noise_atom_one ha0 hac.le hcs hs1 hp0 hp1 hW] at h2
  unfold Mechanism.salesOne at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- The perturbation raises first best. -/
theorem Bench_noise_ge (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 1 ≤ n) (ha0 : 0 ≤ a) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hac : a ≤ c) (hcs : c < s) (hs1 : s ≤ 1) {W : Measure ℝ} (hW : IsLaw a c W) :
    Wd n k a (p * s) p ≤ Bench n k (noise p (erLaw s 0) W) := by
  have hH := Mechanism.isLaw_H ha0 hac hcs hs1 hp0 hp1 hW
  have hF := Mechanism.isLaw_noise_H ha0 hac hcs hs1 hp0 hp1 hW
  haveI := hH.prob
  haveI := hW.prob
  haveI := hF.prob
  have has : a ≤ s := hac.trans hcs.le
  have hs0 : 0 < s := ha0.trans_lt (hac.trans_lt hcs)
  have hG := isLaw_gap has hs0 hs1 hp0 hp1
  haveI := hG.prob
  rw [← Bench_gap has hs0 hs1 hp0 hp1 hkn hn, Bench_eq hG (has.trans hs1) hkn, Bench_eq hF (has.trans hs1) hkn]
  have := intervalIntegral.integral_mono_on (has.trans hs1)
    (intervalIntegrable_comp_tail (gapLaw a p s) (continuous_A (n := n) (k := k)) a 1)
    (intervalIntegrable_comp_tail (noise p (erLaw s 0) W) (continuous_A (n := n) (k := k)) a 1) fun t ht => ?_
  · linarith
  · refine A_monotoneOn hk (tail_mem _ t) (tail_mem _ t) ?_
    rw [tail_gap has hs0 hs1 hp0 hp1 ht.1]
    unfold tail
    rw [noise_real hp0.le hp1 measurableSet_Ioi]
    have : 0 ≤ (1 - p) * W.real (Ioi t) := mul_nonneg (by linarith) measureReal_nonneg
    linarith

/-- **Lemma 4 (perturbing low bids).** For every standard mechanism, the supremum over i.i.d. laws of the
loss is at least (D-2). -/
theorem lemma4 (hk : 1 ≤ k) (hkn : k ≤ n) (hlam : 0 ≤ lam) (ha0 : 0 ≤ a) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (has : a < s) (hs1 : s ≤ 1) {M : Mechanism n k a 1} (hM : M ∈ standard n k a 1) :
    ((stdLower n k lam a p s : ℝ) : EReal) ≤ worstLoss lam M := by
  have ha1 : a ≤ 1 := has.le.trans hs1
  have hn1 : 1 ≤ n := hk.trans hkn
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have key : ∀ η : ℝ, 0 < η → ((stdLower n k lam a p s - η : ℝ) : EReal) ≤ worstLoss lam M := by
    intro η hη
    set S := (M.normalize ha1).symm
    have hS : S.IsStandard := Mechanism.symm_isStandard _ hk hkn (M.normalize_isStandard ha1 hM)
    have hsym := (M.normalize ha1).symm_x_perm
    -- tolerances
    set c := a + min ((s - a) / 2) (η / (2 * n))
    have h1 : 0 < min ((s - a) / 2) (η / (2 * n)) := lt_min (by linarith) (by positivity)
    have hac : a < c := by simp only [c]; linarith
    have hcs : c < s := by
      have := min_le_left ((s - a) / 2) (η / (2 * n)); simp only [c]; linarith
    have hc2 : n * (c - a) ≤ η / 2 := by
      have := min_le_right ((s - a) / 2) (η / (2 * n))
      have e : c - a = min ((s - a) / 2) (η / (2 * n)) := add_sub_cancel_left _ _
      rw [← e] at this
      calc n * (c - a) ≤ n * (η / (2 * n)) := mul_le_mul_of_nonneg_left this hn.le
        _ = η / 2 := by field_simp
    set δ := η / (2 * n * (1 + 2 * (n : ℝ) ^ 2))
    have hδ : 0 < δ := by positivity
    have hδ2 : n * (δ + 2 * ((n : ℝ) ^ 2 * δ)) = η / 2 := by
      simp only [δ]; field_simp
    obtain ⟨W, hW, hrev⟩ := revR_noise_le hk hkn ha0 ha1 hp0 hp1 hac hcs hs1 hδ hS hsym
    have hF := Mechanism.isLaw_noise_H ha0 hac.le hcs hs1 hp0 hp1 hW
    refine le_trans ?_ (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam M F) _ hF)
    refine le_trans ?_ (M.le_loss ha1 ha0 lam hF)
    rw [EReal.coe_le_coe_iff]
    have h2 := M.revR_le_symm ha1 ha0 hF
    have h3 := mul_le_mul_of_nonneg_left (Bench_noise_ge (n := n) (k := k) hk hkn hn1 ha0 hp0 hp1 hac.le hcs hs1 hW) hlam
    unfold stdLower
    have h4 : (n : ℝ) * ((c - a) + (δ + 2 * ((n : ℝ) ^ 2 * δ))) ≤ η := by rw [mul_add, hδ2]; linarith
    linarith
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨y, hy1, hy2⟩ := EReal.lt_iff_exists_real_btwn.1 hx
  rw [EReal.coe_lt_coe_iff] at hy2
  refine hy1.trans_le ?_
  have := key (stdLower n k lam a p s - y) (by linarith)
  rwa [sub_sub_cancel] at this

end RMUA
