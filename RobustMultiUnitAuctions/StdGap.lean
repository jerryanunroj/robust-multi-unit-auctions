import RobustMultiUnitAuctions.LastUnit

/-!
# A strict improvement over every common reserve (Section 6.2 and Appendix D.2)
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam p q t s : ℝ}

/-! ### An auction with two formats: a reserve, or the modified no-reserve auction -/

theorem measurable_cntOn (U : Finset (Fin n)) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable fun v : Fin n → ℝ => cntOn U S v := by
  classical
  have : (fun v : Fin n → ℝ => cntOn U S v) = fun v => ∑ i ∈ U, if v i ∈ S then 1 else 0 := by
    ext v; unfold cntOn; rw [card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite ((measurable_pi_apply i) hS) measurable_const measurable_const

/-- Format `true` is the modified no-reserve auction, format `false` is `Vick(s)`. -/
def altWins (k : ℕ) (a t : ℝ) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  if ω.1.1 = true then lastWins k a t ω.2 v i else vickWins k ω.1.2 ω.2 v i

theorem measurableSet_lastWins (i : Fin n) :
    MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | lastWins k a t z.1.2 z.2 i} := by
  classical
  have h1 : MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | vickWins k a z.1.2 z.2 i} := by
    have hm : Measurable fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) =>
        ((((false, a), z.1.2), z.2) : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ)) := by fun_prop
    exact hm (measurableSet_vickWins i)
  have h2 : MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) |
      cntOn (Finset.univ.erase i) (Ici t) z.2 = k - 1} :=
    ((measurable_cntOn _ measurableSet_Ici).comp measurable_snd) (measurableSet_singleton (k - 1))
  have h3 : MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | t ≤ z.2 i} :=
    measurableSet_le measurable_const (meas_bid i)
  exact h1.inter (h2.imp h3)

theorem measurableSet_altWins (i : Fin n) :
    MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | altWins k a t z.1 z.2 i} := by
  have hb : MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | z.1.1.1 = true} :=
    (by fun_prop : Measurable fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) => z.1.1.1)
      (measurableSet_singleton true)
  have : {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | altWins k a t z.1 z.2 i} =
      ({z | z.1.1.1 = true} ∩ {z | lastWins k a t z.1.2 z.2 i}) ∪
      ({z | z.1.1.1 = true}ᶜ ∩ {z | vickWins k z.1.1.2 z.1.2 z.2 i}) := by
    ext z
    simp only [altWins, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    split_ifs with h <;> simp [h]
  rw [this]
  exact (hb.inter (measurableSet_lastWins i)).union (hb.compl.inter (measurableSet_vickWins i))

theorem altWins_cap (hkn : k ≤ n) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    {i | altWins k a t ω v i}.ncard ≤ k := by
  unfold altWins
  split_ifs
  · exact lastWins_cap hkn _ v
  · rw [ncard_vickWins]; exact min_le_right _ _

theorem monoRule_alt (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) : MonoRule a b (altWins k s t ω) := by
  unfold altWins
  split_ifs
  · exact monoRule_last _
  · exact monoRule_vick _

/-- The auction that draws a format from `ℓ`, with the modified no-reserve auction in place of pooling. -/
noncomputable def altAuction (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (t : ℝ) (ℓ : Lottery a b) :
    CoinMechanism n k a b :=
  critMech ha hab (ℓ.coinLaw.prod (permLaw n)) (altWins k a t) measurableSet_altWins
    (fun ω v _ => altWins_cap hkn ω v) monoRule_alt

theorem vickWins_not_low (hk : 1 ≤ k) (hkn : k ≤ n) {v : Fin n → ℝ} {i : Fin n} (hi : v i < ordStat v k)
    (s : ℝ) (π : Equiv.Perm (Fin n)) : ¬ vickWins k s π v i := by
  classical
  intro h2
  rw [lt_ordStat_iff _ hk hkn] at hi
  unfold vickWins at h2
  have h3 : (Finset.univ.filter fun j => v j ∈ Ioi (v i)) ⊆
      (Finset.univ.filter fun j => s ≤ v j ∧ beats v π j i) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioi] at hj ⊢
    exact ⟨h2.1.trans hj.le, Or.inl hj⟩
  have h4 := Finset.card_le_card h3
  have h5 : cnt (Ioi (v i)) v = #(Finset.univ.filter fun j => v j ∈ Ioi (v i)) := by unfold cnt; congr
  have h6 := h2.2
  rw [h5] at hi
  have : #(Finset.univ.filter fun j => s ≤ v j ∧ beats v π j i) < k := by convert h6
  omega

/-- The modified auction is standard. -/
theorem altAuction_standard (ha : 0 ≤ a) (hab : a ≤ b) (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℝ) (ℓ : Lottery a b) :
    (altAuction ha hab hkn t ℓ).toMechanism ∈ standard n k a b := by
  intro v _ i hi
  change (ℓ.coinLaw.prod (permLaw n)).real {ω | altWins k a t ω v i} = 0
  have : {ω : (Bool × ℝ) × Equiv.Perm (Fin n) | altWins k a t ω v i} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, altWins]
    split_ifs
    · exact fun h => vickWins_not_low hk hkn hi _ _ h.1
    · exact vickWins_not_low hk hkn hi _ _
  rw [this]; simp

/-- Realized payments. -/
noncomputable def altPay (k : ℕ) (a b t : ℝ) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) : ℝ :=
  ∑ i, critPay a b (altWins k a t ω) v i

theorem measurable_altPay (hab : a ≤ b) :
    Measurable fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) => altPay k a b t z.1 z.2 :=
  Finset.measurable_sum _ fun i _ => measurable_critPay hab measurableSet_altWins monoRule_alt i

theorem altPay_mem (ha : 0 ≤ a) (hab : a ≤ b) (ω : (Bool × ℝ) × Equiv.Perm (Fin n))
    (v : Fin n → ℝ) : altPay k a b t ω v ∈ Set.Icc 0 (n * b) := by
  unfold altPay
  refine ⟨Finset.sum_nonneg fun i _ => (critPay_mem ha hab v i).1, ?_⟩
  calc _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => (critPay_mem ha hab v i).2
    _ = _ := by simp

theorem integrable_altPay (ha : 0 ≤ a) (hab : a ≤ b) (ℓ : Lottery a b) (F : Measure ℝ)
    [IsProbabilityMeasure F] :
    Integrable (fun z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) => altPay k a b t z.1 z.2)
      ((ℓ.coinLaw.prod (permLaw n)).prod (iid n F)) := by
  refine Integrable.of_bound (C := n * b) (measurable_altPay hab).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have := altPay_mem (k := k) (t := t) ha hab z.1 z.2
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

theorem sum_p_altAuction (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b)
    (v : Fin n → ℝ) : ∑ i, (altAuction ha hab hkn t ℓ).toMechanism.p v i =
      ∫ ω, altPay k a b t ω v ∂(ℓ.coinLaw.prod (permLaw n)) := by
  unfold altPay
  rw [integral_finset_sum]
  · rfl
  · intro i _
    refine Integrable.of_bound (C := b) (((measurable_critPay hab (measurableSet_altWins (t := t) (a := a))
      monoRule_alt i).comp (measurable_id.prodMk measurable_const :
        Measurable fun ω : (Bool × ℝ) × Equiv.Perm (Fin n) => (ω, v))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    have := critPay_mem (W := altWins k a t ω) ha hab v i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

/-- Expected revenue of the two-format auction. -/
theorem loss_alt (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hk : 1 ≤ k) (hkn : k < n) (hat : a ≤ t) (htb : t ≤ b)
    (ℓ : Lottery a b) {F : Measure ℝ} (hF : IsLaw a b F) :
    loss lam (altAuction ha hab hkn.le t ℓ).toMechanism F =
      ((lam * Bench n k F - (∫ s, RV n k b F s ∂ℓ.KV +
        ℓ.KP.real univ * (RV n k b F a + ∫ v, gainR k t v ∂(iid n F))) : ℝ) : EReal) := by
  haveI := hF.prob
  have hint := integrable_altPay (n := n) (k := k) (t := t) ha hab ℓ F
  have h0 : Integrable (fun v => ∑ i, (altAuction ha hab hkn.le t ℓ).toMechanism.p v i) (iid n F) := by
    simp_rw [sum_p_altAuction ha hab hkn.le ℓ]; exact hint.integral_prod_right
  unfold loss Rev
  rw [eexp_of_integrable h0, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  congr 1
  simp_rw [sum_p_altAuction ha hab hkn.le ℓ]
  rw [← integral_integral_swap (f := fun ω v => altPay k a b t ω v) hint]
  have h2 := hint.integral_prod_left
  simp only at h2
  rw [integral_prod _ h2, ℓ.integral_coinLaw h2.integral_prod_left]
  congr 1
  · refine integral_congr_ae (ℓ.suppV.mono fun s hs => ?_)
    have : ∀ π : Equiv.Perm (Fin n), ∫ v, altPay k a b t ((false, s), π) v ∂(iid n F) =
        RV n k b F s := fun π => by
      rw [← integral_vick hF ha hs hkn.le π]
      have e : altWins k a t ((false, s), π) = vickWins k s π := by ext v i; simp [altWins]
      simp only [altPay, e]
    simp [this]
  · have : ∀ (s : ℝ) (π : Equiv.Perm (Fin n)), ∫ v, altPay k a b t ((true, s), π) v ∂(iid n F) =
        RV n k b F a + ∫ v, gainR k t v ∂(iid n F) := fun s π => by
      have e : altWins k a t ((true, s), π) = lastWins k a t π := by ext v i; simp [altWins]
      simp only [altPay, e]
      rw [integral_congr_ae (hF.ae_box.mono fun v hv => last_revenue ha hab hk hkn hat htb π hv),
        integral_add ?_ (integrable_gainR ha hb1 hk hkn htb hF), integral_vick hF ha ⟨le_rfl, hab⟩ hkn.le π]
      refine (integrable_congr (hF.ae_box.mono fun v hv => vick_revenue ha ⟨le_rfl, hab⟩ hkn.le π hv)).2 ?_
      exact ((integrable_comp_cnt F measurableSet_Ici
        (fun j => ((min j k : ℕ) : ℝ))).const_mul a).add (integrable_excess hF ha ⟨le_rfl, hab⟩ hkn.le)
    simp only [this]
    simp

/-! ### The cutoff `a_s` -/

/-- The cutoff `a_s=π₀/g_{k-1}(π₀)` of Section 6.1. -/
noncomputable def aS (n k : ℕ) (lam : ℝ) : ℝ := pZero n k lam / gj n k (k - 1) (pZero n k lam)

/-- `g_{k-1}(p)=p+(1-p)/(n-k+1)`. -/
theorem gj_last (hk : 1 ≤ k) : gj n k (k - 1) p = p + (1 - p) / (n - k + 1) := by
  have hc : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
  unfold gj; rw [hc]
  have : ((k : ℝ) - (k - 1)) / (n - (k - 1)) = 1 / (n - k + 1) := by congr 1 <;> ring
  rw [this]; ring

/-- `g_j(p)` decreases with `j`. -/
theorem gj_strictAnti (hkn : k < n) (hp1 : p < 1) {i j : ℕ} (hij : i < j) (hj : j < k) :
    gj n k j p < gj n k i p := by
  unfold gj
  have h1 : (j : ℝ) < k := by exact_mod_cast hj
  have h2 : (k : ℝ) < n := by exact_mod_cast hkn
  have h3 : (i : ℝ) < j := by exact_mod_cast hij
  have : ((k : ℝ) - j) / (n - j) < (k - i) / (n - i) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  nlinarith

theorem lt_gj_last (hk : 1 ≤ k) (hkn : k < n) (hp1 : p < 1) : p < gj n k (k - 1) p := by
  rw [gj_last hk]
  have h2 : (k : ℝ) < n := by exact_mod_cast hkn
  have : 0 < (1 - p) / (n - k + 1) := div_pos (by linarith) (by linarith)
  linarith

/-- The average `g(p)` is at least its smallest term, strictly for several units. -/
theorem gj_last_le_gg (hk : 1 ≤ k) (hkn : k < n) (hp0 : 0 < p) (hp1 : p < 1) :
    gj n k (k - 1) p ≤ gg n k p ∧ (1 < k → gj n k (k - 1) p < gg n k p) ∧
      (k = 1 → gj n k (k - 1) p = gg n k p) := by
  have hD := D_pos (n := n) hk hp0.le hp1
  have e : gj n k (k - 1) p = ∑ j ∈ range k, binP (n - 1) j p / D n k p * gj n k (k - 1) p := by
    rw [← Finset.sum_mul, ← Finset.sum_div, ← D_eq_sum hkn.le hk, div_self hD.ne', one_mul]
  have hw : ∀ j ∈ range k, 0 < binP (n - 1) j p / D n k p := fun j hj =>
    div_pos (binP_pos (by have := Finset.mem_range.1 hj; omega) hp0 hp1) hD
  have hle : ∀ j ∈ range k, binP (n - 1) j p / D n k p * gj n k (k - 1) p ≤
      binP (n - 1) j p / D n k p * gj n k j p := fun j hj => by
    refine mul_le_mul_of_nonneg_left ?_ (hw j hj).le
    rcases eq_or_lt_of_le (by have := Finset.mem_range.1 hj; omega : j ≤ k - 1) with h | h
    · rw [h]
    · exact (gj_strictAnti hkn hp1 h (by omega)).le
  rw [gg_eq_sum hk hkn.le hp0.le hp1]
  refine ⟨e.le.trans (Finset.sum_le_sum hle), fun h => e.trans_lt (Finset.sum_lt_sum hle
    ⟨0, Finset.mem_range.2 (by omega), ?_⟩), fun h => ?_⟩
  · exact mul_lt_mul_of_pos_left (gj_strictAnti hkn hp1 (by omega) (by omega)) (hw 0 (Finset.mem_range.2 (by omega)))
  · subst h; rw [e]; simp

/-- `a₀≤a_s<1`, with equality between the two cutoffs exactly for `k=1`. -/
theorem aS_order (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    aZero n k lam ≤ aS n k lam ∧ aS n k lam < 1 ∧ (aZero n k lam = aS n k lam ↔ k = 1) := by
  have hp := pZero_spec hk hkn hlam
  have h1 := gj_last_le_gg hk hkn hp.1.1 hp.1.2
  have h2 := lt_gj_last hk hkn hp.1.2
  have h3 := hp.1.1.trans h2
  refine ⟨div_le_div_of_nonneg_left hp.1.1.le h3 h1.1, (div_lt_one h3).2 h2, fun h => ?_, fun h => ?_⟩
  · by_contra hne
    exact (div_lt_div_of_pos_left hp.1.1 h3 (h1.2.1 (by omega))).ne h
  · unfold aZero aS; rw [h1.2.2 h]

/-! ### The margin away from `F_{p,s}` -/

namespace ResHyp
variable (H : ResHyp n k lam a p s)
include H

/-- If the layer loss falls short by `c` on an interval inside the gap, the loss falls short by `c` times
its length. -/
theorem margin {x₁ x₂ c : ℝ} (h1 : a ≤ x₁) (h12 : x₁ ≤ x₂) (h2 : x₂ ≤ s) {F : Measure ℝ} (hF : IsLaw a 1 F)
    (hc : ∀ t ∈ Set.Ioo x₁ x₂, lam * A n k (tail F t) - lam / h n k p * C n k (tail F t) + c ≤
      lam * A n k p - lam / h n k p * C n k p) :
    lotLoss n k a 1 lam H.lottery F ≤ lotLoss n k a 1 lam H.lottery (gapLaw a p s) - (x₂ - x₁) * c := by
  haveI := hF.prob
  haveI := H.isLaw.prob
  have hs1 := H.hs1
  have ha1 := H.ha1.le
  rw [H.lottery_has.layers ha1 H.hkn.le hF, H.lottery_has.layers ha1 H.hkn.le H.isLaw]
  have i1 := H.lottery_has.intervalIntegrable_ell (n := n) (k := k) (lam := lam) ha1 F
  have i2 := H.lottery_has.intervalIntegrable_ell (n := n) (k := k) (lam := lam) ha1 (gapLaw a p s)
  have i3 : IntervalIntegrable ((Set.Ioo x₁ x₂).indicator fun _ => c) volume a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha1]
    exact (integrable_const c).indicator measurableSet_Ioo
  have e3 : ∫ t in a..1, (Set.Ioo x₁ x₂).indicator (fun _ => c) t = (x₂ - x₁) * c := by
    rw [intervalIntegral.integral_of_le ha1, integral_Ioc_eq_integral_Ioo,
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.2 (Set.Ioo_subset_Ioo h1 (h2.trans hs1))]
    simp [h12]
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc a 1)),
      ell n k lam (t * resDens n k lam p s t) ((t - a) * 0) (H.lottery.cdf t) (tail F t) +
        (Set.Ioo x₁ x₂).indicator (fun _ => c) t ≤
      ell n k lam (t * resDens n k lam p s t) ((t - a) * 0) (H.lottery.cdf t) (tail (gapLaw a p s) t) := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := 1)).symm]
    filter_upwards [H.pointwise, ae_restrict_mem measurableSet_Ioo] with t ht ht1
    by_cases hm : t ∈ Set.Ioo x₁ x₂
    · rw [Set.indicator_of_mem hm]
      have hts : t < s := hm.2.trans_le h2
      have e1 : resDens n k lam p s t = 0 := by unfold resDens; rw [if_neg (fun h2 => not_lt.2 hts.le h2.1)]
      have e2 : H.lottery.cdf t = lam / h n k p := by
        rw [H.lottery_cdf ⟨ht1.1.le, ht1.2.le⟩]; unfold Kcdf; rw [if_pos hts]
      rw [tail_gap_low H.has H.hs0 H.hs1 H.hp0 H.hp1 ht1.1.le hts, e1, e2]
      have := hc t hm
      unfold ell; linarith
    · rw [Set.indicator_of_notMem hm, add_zero]
      by_cases he : tail F t = tail (gapLaw a p s) t
      · rw [he]
      · exact (ht _ (tail_mem F t) he).le
  have := intervalIntegral.integral_mono_ae_restrict ha1 (i1.add i3) i2 (by
    rwa [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := a) (b := 1))] at hae)
  rw [intervalIntegral.integral_add i1 i3, e3] at this
  linarith

end ResHyp

/-! ### Strict improvement -/

theorem hasDerivAt_B (hk : 1 ≤ k) (h0 : 0 ≤ q) (h1 : q < 1) :
    HasDerivAt (B n k lam) (n * D n k q * (lam - h n k q)) q := by
  refine (((hasDerivAt_A q).const_mul lam).sub (hasDerivAt_C q)).congr_deriv ?_
  rw [← h_mul_D hk h0 h1]; ring

theorem B_strictMono (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    StrictMonoOn (B n k lam) (Set.Icc 0 (pZero n k lam)) := by
  have hp := pZero_spec hk hkn hlam
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_B.continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  have hq1 := hq.2.trans hp.1.2
  rw [(hasDerivAt_B hk hq.1.le hq1).deriv]
  have := h_strictMonoOn hk hkn ⟨hq.1.le, hq1⟩ ⟨hp.1.1.le, hp.1.2⟩ hq.2
  rw [hp.2] at this
  exact mul_pos (mul_pos hn (D_pos hk hq.1.le hq1)) (sub_pos.2 this)

theorem B_strictAnti (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    StrictAntiOn (B n k lam) (Set.Icc (pZero n k lam) 1) := by
  have hp := pZero_spec hk hkn hlam
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_B.continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  have hq0 := hp.1.1.trans hq.1
  rw [(hasDerivAt_B hk hq0.le hq.2).deriv]
  have := h_strictMonoOn hk hkn ⟨hp.1.1.le, hp.1.2⟩ ⟨hq0.le, hq.2⟩ hq.1
  rw [hp.2] at this
  exact mul_neg_of_pos_of_neg (mul_pos hn (D_pos hk hq0.le hq.2)) (sub_neg.2 this)

/-- `B_β(q)=λA(q)-βC(q)`. -/
noncomputable def Bbeta (n k : ℕ) (lam β q : ℝ) : ℝ := lam * A n k q - β * C n k q

namespace ResHyp
variable (H : ResHyp n k lam a p s)
include H

theorem h_pos' (hp1 : p < 1) : 0 < h n k p := h_pos H.hk H.hkn H.hp0 hp1

theorem Bbeta_eq (hp1 : p < 1) (q : ℝ) :
    Bbeta n k lam (lam / h n k p) q = lam / h n k p * B n k (h n k p) q := by
  have := (H.h_pos' hp1).ne'
  unfold Bbeta B; field_simp

theorem pZero_h (hp1 : p < 1) : pZero n k (h n k p) = p := by
  have h1 := pZero_spec H.hk H.hkn (H.h_pos' hp1)
  exact (h_strictMonoOn H.hk H.hkn).injOn ⟨h1.1.1.le, h1.1.2⟩ ⟨H.hp0.le, hp1⟩ h1.2

/-- Outside `(p-ε,p+ε)` the integrand `B_β` is below its maximum by the constant of Appendix D.2. -/
theorem Bbeta_margin (hp1 : p < 1) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < p) (h2 : ε < 1 - p) :
    0 < Bbeta n k lam (lam / h n k p) p -
      max (Bbeta n k lam (lam / h n k p) (p - ε)) (Bbeta n k lam (lam / h n k p) (p + ε)) ∧
    ∀ q ∈ Set.Icc (0 : ℝ) 1, q ≤ p - ε ∨ p + ε ≤ q → Bbeta n k lam (lam / h n k p) q ≤
      max (Bbeta n k lam (lam / h n k p) (p - ε)) (Bbeta n k lam (lam / h n k p) (p + ε)) := by
  have hh := H.h_pos' hp1
  have hβ : 0 < lam / h n k p := div_pos H.hlam hh
  have m1 := B_strictMono H.hk H.hkn hh
  have m2 := B_strictAnti H.hk H.hkn hh
  rw [H.pZero_h hp1] at m1 m2
  simp only [H.Bbeta_eq hp1]
  constructor
  · rw [sub_pos, max_lt_iff]
    exact ⟨mul_lt_mul_of_pos_left (m1 ⟨by linarith, by linarith⟩ ⟨H.hp0.le, le_rfl⟩ (by linarith)) hβ,
      mul_lt_mul_of_pos_left (m2 ⟨le_rfl, hp1.le⟩ ⟨by linarith, by linarith⟩ (by linarith)) hβ⟩
  · rintro q hq (h | h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left
        (m1.monotoneOn ⟨hq.1, by linarith⟩ ⟨by linarith, by linarith⟩ h) hβ.le)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left
        (m2.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hq.2⟩ h) hβ.le)

/-- The reserve lottery with a fraction `θ` of the floor draws switched to the modified auction. -/
noncomputable def switched {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Lottery a 1 where
  KV := ENNReal.ofReal ((1 - θ) * (lam / h n k p)) • Measure.dirac a +
    (volume.restrict (Set.Ioo a 1)).withDensity fun t => ENNReal.ofReal (resDens n k lam p s t)
  KP := ENNReal.ofReal (θ * (lam / h n k p)) • Measure.dirac a
  prob := by
    have h2 := H.lottery.prob
    rw [H.lottery_KP, add_zero, H.lottery_has.eqV] at h2
    have h3 := H.beta_nonneg
    convert h2 using 1
    rw [add_right_comm, ← add_smul, ← ENNReal.ofReal_add (mul_nonneg (by linarith) h3) (mul_nonneg h0 h3)]
    congr 3; ring
  supp := by
    have h2 := H.lottery.supp
    rw [H.lottery_KP, add_zero, H.lottery_has.eqV] at h2
    have h3 := H.beta_nonneg
    rw [add_right_comm, ← add_smul, ← ENNReal.ofReal_add (mul_nonneg (by linarith) h3) (mul_nonneg h0 h3)]
    rw [show (1 - θ) * (lam / h n k p) + θ * (lam / h n k p) = lam / h n k p by ring]
    exact h2

/-- Loss of the switched auction. -/
theorem loss_switched {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (ht : t ∈ Set.Icc a 1) {F : Measure ℝ} (hF : IsLaw a 1 F) :
    loss lam (altAuction H.ha0 H.ha1.le H.hkn.le t (H.switched h0 h1)).toMechanism F =
      ((lotLoss n k a 1 lam H.lottery F -
        θ * (lam / h n k p * ∫ v, gainR k t v ∂(iid n F)) : ℝ) : EReal) := by
  haveI := hF.prob
  rw [loss_alt H.ha0 H.ha1.le le_rfl H.hk H.hkn ht.1 ht.2 _ hF, EReal.coe_eq_coe_iff,
    lotLoss_reserve _ H.lottery_KP]
  have h3 := H.beta_nonneg
  have hRV := integrable_RV (n := n) (k := k) H.lottery (F := F)
  rw [H.lottery_has.eqV] at hRV ⊢
  haveI := isFinite_dens_part H.lottery_has.iV
  have hdir : ∀ c : ℝ, 0 ≤ c → ∫ s, RV n k 1 F s ∂(ENNReal.ofReal c • Measure.dirac a) = c * RV n k 1 F a :=
    fun c hc => by rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]
  have hint : ∀ c : ℝ, Integrable (fun s => RV n k 1 F s) (ENNReal.ofReal c • Measure.dirac a) := fun c =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  have eKP : (H.switched h0 h1).KP.real univ = θ * (lam / h n k p) := by
    simp only [switched, measureReal_def, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.toReal_ofReal (mul_nonneg h0 h3)
  rw [eKP]
  simp only [switched]
  rw [integral_add_measure (hint _) hRV.right_of_add_measure, integral_add_measure (hint _) hRV.right_of_add_measure,
    hdir _ h3, hdir _ (mul_nonneg (by linarith) h3)]
  ring

/-- The expected gain (Section 6.2, called `κ` in Appendix D.2) from the modified auction at `F_{p,s}`, including the probability `β=λ/h(p)` of a
floor draw. -/
noncomputable def _root_.RMUA.gainB (n k : ℕ) (lam a p t : ℝ) : ℝ :=
  lam / h n k p * (n * binP (n - 1) (k - 1) p * (p * t - a * gj n k (k - 1) p))

/-- The margin `δ` of Appendix D.2. -/
noncomputable def _root_.RMUA.marginC (n k : ℕ) (lam p s t ε : ℝ) : ℝ :=
  min ε (s - t) * (Bbeta n k lam (lam / h n k p) p -
    max (Bbeta n k lam (lam / h n k p) (p - ε)) (Bbeta n k lam (lam / h n k p) (p + ε)))

/-- **Appendix D.2 with the explicit probability.** Take any price `t` in the gap with `pt>a g_{k-1}(p)` and any
`0<ε<min{t-a,p,1-p,b_t/(2k(1+4n))}`. Using the modified auction instead of the floor reserve with probability
`θ=min{1,δ/(2k)}` gives a standard auction, truthful for every realization of its coins, whose loss against every law is below
the best common reserve's worst loss by at least `min{θb_t/2,δ/2}>0`. -/
theorem improvement_explicit (hp1 : p < 1) {t ε : ℝ} (hat : a < t) (ht2 : t < s)
    (hpt : a * gj n k (k - 1) p < p * t) (hε0 : 0 < ε)
    (hε : ε < min (min (t - a) (min p (1 - p))) (gainB n k lam a p t / (2 * (k * (1 + 4 * n))))) :
    0 < gainB n k lam a p t ∧ 0 < marginC n k lam p s t ε ∧
    ∃ (h0 : 0 ≤ min 1 (marginC n k lam p s t ε / (2 * k))) (h1 : min 1 (marginC n k lam p s t ε / (2 * k)) ≤ 1),
      let θ := min 1 (marginC n k lam p s t ε / (2 * k))
      let M := altAuction H.ha0 H.ha1.le H.hkn.le t (H.switched h0 h1)
      0 < θ ∧ M.toMechanism ∈ standard n k a 1 ∧ M.ExPostTruthful ∧
        ∀ F ∈ Laws a 1, loss lam M.toMechanism F ≤ ((lotLoss n k a 1 lam H.lottery (gapLaw a p s) -
          min (θ * (gainB n k lam a p t / 2)) (marginC n k lam p s t ε / 2) : ℝ) : EReal) := by
  have hk := H.hk
  have hkn := H.hkn
  have hp0 := H.hp0
  have hh := H.h_pos' hp1
  have hβ : 0 < lam / h n k p := div_pos H.hlam hh
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have has := (H.gap hp1).1
  have htb : t ≤ 1 := ht2.le.trans H.hs1
  -- the gain in Section 6.2
  unfold gainB marginC at *
  set bt := lam / h n k p * (n * binP (n - 1) (k - 1) p * (p * t - a * gj n k (k - 1) p))
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hbt : 0 < bt := mul_pos hβ (mul_pos (mul_pos hn (binP_pos (by omega) hp0 hp1)) (sub_pos.2 hpt))
  -- the tolerance
  have hK : (0 : ℝ) < k * (1 + 4 * n) := by positivity
  obtain ⟨hε1, hε4⟩ := lt_min_iff.1 hε
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε1
  obtain ⟨hε2, hε3⟩ := lt_min_iff.1 hε2
  obtain ⟨hm1, hm2⟩ := H.Bbeta_margin hp1 hε0 hε2 hε3
  set c := Bbeta n k lam (lam / h n k p) p -
      max (Bbeta n k lam (lam / h n k p) (p - ε)) (Bbeta n k lam (lam / h n k p) (p + ε))
  set δ := min ε (s - t) * c
  have hδ : 0 < δ := mul_pos (lt_min hε0 (sub_pos.2 ht2)) hm1
  set θ := min 1 (δ / (2 * k))
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hβ1 : lam / h n k p ≤ 1 := by
    have h1 := H.lottery.cdf_mem a
    rw [H.lottery_cdf ⟨le_rfl, H.ha1.le⟩] at h1
    unfold Kcdf at h1; rw [if_pos has] at h1; exact h1.2
  refine ⟨hbt, hδ, hθ0.le, hθ1, hθ0, altAuction_standard _ _ hk _ _ _, critMech_exPostTruthful _ _ _ _ _ _ _, fun F hF => ?_⟩
  haveI := IsLaw.prob hF
  rw [H.loss_switched hθ0.le hθ1 ⟨hat.le, htb⟩ hF, EReal.coe_le_coe_iff]
  have finish : ∀ y : ℝ, lotLoss n k a 1 lam H.lottery F ≤
      lotLoss n k a 1 lam H.lottery (gapLaw a p s) - y → δ ≤ y →
      lotLoss n k a 1 lam H.lottery F - θ * (lam / h n k p * ∫ v, gainR k t v ∂(iid n F)) ≤
        lotLoss n k a 1 lam H.lottery (gapLaw a p s) - min (θ * (bt / 2)) (δ / 2) := by
    intro y hy hδy
    have hG : |∫ v, gainR k t v ∂(iid n F)| ≤ k := by
      have := norm_integral_le_of_norm_le_const (μ := iid n F) (f := fun v => gainR k t v) (C := k)
        (hF.ae_box.mono fun v hv => abs_gainR_le H.ha0 le_rfl hk hkn htb hv)
      simpa using this
    have h3 : -(k : ℝ) ≤ lam / h n k p * ∫ v, gainR k t v ∂(iid n F) := by
      have := (abs_le.1 hG).1
      nlinarith
    have h4 : θ * k ≤ δ / 2 := by
      calc θ * k ≤ δ / (2 * k) * k := mul_le_mul_of_nonneg_right (min_le_right _ _) hk0.le
        _ = δ / 2 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h3 hθ0.le
    linarith [min_le_right (θ * (bt / 2)) (δ / 2)]
  by_cases h1 : tail F (a + ε) ≤ p + ε
  · by_cases h2 : p - ε ≤ wtail F t
    · -- both tail conditions hold
      have hg := gain_lower (t := t) H.ha0 le_rfl hk hkn htb hε0 hε1 ⟨hp0.le, hp1.le⟩ hF h1 h2
      have h3 : bt / 2 ≤ lam / h n k p * ∫ v, gainR k t v ∂(iid n F) := by
        have h4 := mul_le_mul_of_nonneg_left hg hβ.le
        have h5 : lam / h n k p * (k * (1 + 4 * n) * ε) ≤ bt / 2 := by
          rw [lt_div_iff₀ (by positivity)] at hε4
          have h6 : 0 ≤ (k : ℝ) * (1 + 4 * n) * ε := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hβ1 h6]
        rw [mul_sub] at h4; linarith
      have h4 := (H.worst hF).1
      have h5 := mul_le_mul_of_nonneg_left h3 hθ0.le
      linarith [min_le_left (θ * (bt / 2)) (δ / 2)]
    · push Not at h2
      have hm := H.margin (c := c) hat.le ht2.le le_rfl hF fun z hz => by
        have hz1 : tail F z ≤ p - ε := le_trans (measureReal_mono fun x (hx : z < x) =>
          show t ≤ x by linarith [hz.1]) h2.le
        have := hm2 _ (tail_mem F z) (Or.inl hz1)
        change Bbeta n k lam (lam / h n k p) (tail F z) + c ≤ Bbeta n k lam (lam / h n k p) p
        linarith
      exact finish _ hm (mul_le_mul_of_nonneg_right (min_le_right _ _) hm1.le)
  · push Not at h1
    have hm := H.margin (x₁ := a) (x₂ := a + ε) (c := c) le_rfl (by linarith) (by linarith) hF fun z hz => by
      have hz1 : p + ε ≤ tail F z := h1.le.trans (tail_antitone F hz.2.le)
      have := hm2 _ (tail_mem F z) (Or.inr hz1)
      change Bbeta n k lam (lam / h n k p) (tail F z) + c ≤ Bbeta n k lam (lam / h n k p) p
      linarith
    refine finish _ hm (mul_le_mul_of_nonneg_right ?_ hm1.le)
    rw [add_sub_cancel_left]; exact min_le_left _ _

/-- **Section 6.2.** If the floor is used with positive probability and `ps>a g_{k-1}(p)`, then a standard
auction, truthful for every realization of its coins, has worst-case loss strictly below that of the best
common reserve. The proof takes `t` halfway between `a g_{k-1}(p)/p` and `s`. -/
theorem improvement (hp1 : p < 1) (ha : 0 < a) (hgap : a * gj n k (k - 1) p < p * s) :
    ∃ M : CoinMechanism n k a 1, M.toMechanism ∈ standard n k a 1 ∧ M.ExPostTruthful ∧ ∃ η > 0,
      ∀ F ∈ Laws a 1, loss lam M.toMechanism F ≤
        ((lotLoss n k a 1 lam H.lottery (gapLaw a p s) - η : ℝ) : EReal) := by
  have hp0 := H.hp0
  have ht₀ : a * gj n k (k - 1) p / p < s := by rw [div_lt_iff₀ hp0]; linarith
  have hat₀ : a < a * gj n k (k - 1) p / p := by
    rw [lt_div_iff₀ hp0]; exact mul_lt_mul_of_pos_left (lt_gj_last H.hk H.hkn hp1) ha
  set t := (a * gj n k (k - 1) p / p + s) / 2 with ht
  have ht1 : a * gj n k (k - 1) p / p < t := by linarith
  have ht2 : t < s := by linarith
  have hat : a < t := hat₀.trans ht1
  have hpt : a * gj n k (k - 1) p < p * t := by
    have := (div_lt_iff₀ hp0).1 ht1; linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := H.hkn; omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by have := H.hk; omega : 0 < k)
  have hbt : 0 < gainB n k lam a p t := mul_pos (div_pos H.hlam (H.h_pos' hp1))
    (mul_pos (mul_pos hn (binP_pos (by have := H.hkn; have := H.hk; omega) hp0 hp1)) (sub_pos.2 hpt))
  obtain ⟨ε, hε0, hε⟩ : ∃ ε, 0 < ε ∧ ε < min (min (t - a) (min p (1 - p))) (gainB n k lam a p t / (2 * (k * (1 + 4 * n)))) :=
    exists_between (lt_min (lt_min (sub_pos.2 hat) (lt_min hp0 (sub_pos.2 hp1))) (by positivity))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H.improvement_explicit hp1 hat ht2 hpt hε0 hε
  exact ⟨_, h6, h7, _, lt_min (mul_pos h5 (half_pos h1)) (half_pos h2), h8⟩

end ResHyp

end RMUA
