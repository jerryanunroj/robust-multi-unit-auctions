import RobustMultiUnitAuctions.Generous
import RobustMultiUnitAuctions.Lotteries

/-!
# No generous reserve distribution is optimal (from an earlier version of the paper)

For one unit and `a̲ < a < a₀`, every generous second-price auction, with any reserve distribution, has
worst loss strictly above the best standard loss.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n : ℕ} {a s lam ε : ℝ}

/-! ### Raising the floor atom switches the exception off -/

/-- The law of `max v (a+ε)`. -/
noncomputable def liftLaw (a ε : ℝ) (F : Measure ℝ) : Measure ℝ := F.map fun t => max t (a + ε)

section lift
variable {F : Measure ℝ} (hF : IsLaw a 1 F) (h0 : 0 < ε) (h1 : ε < 1 - a)
include hF h0 h1

theorem lift_real {S : Set ℝ} (hS : MeasurableSet S) :
    (liftLaw a ε F).real S = F.real {t | max t (a + ε) ∈ S} := by
  have hm : Measurable fun t : ℝ => max t (a + ε) := measurable_id.max measurable_const
  unfold liftLaw
  rw [measureReal_def, Measure.map_apply hm hS]; rfl

theorem isLaw_lift : IsLaw a 1 (liftLaw a ε F) := by
  haveI := hF.prob
  refine ⟨Measure.isProbabilityMeasure_map (measurable_id.max measurable_const).aemeasurable, ?_⟩
  have hm : Measurable fun t : ℝ => max t (a + ε) := measurable_id.max measurable_const
  unfold liftLaw
  rw [Measure.map_apply hm measurableSet_Icc.compl]
  refine measure_mono_null (fun t ht => ?_) hF.supp
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht ⊢
  rcases ht with h | h
  · left; exact (le_max_left _ _).trans_lt h
  · right; rcases lt_max_iff.1 h with h | h
    · exact h
    · linarith

theorem tail_lift (t : ℝ) : tail (liftLaw a ε F) t = if t < a + ε then 1 else tail F t := by
  haveI := hF.prob
  unfold tail
  rw [lift_real hF h0 h1 measurableSet_Ioi]
  split_ifs with h
  · rw [show {x | max x (a + ε) ∈ Ioi t} = Set.univ from by ext x; simp [h]]; simp
  · congr 1; ext x; simp [h]

theorem wtail_lift (t : ℝ) : wtail (liftLaw a ε F) t = if t ≤ a + ε then 1 else wtail F t := by
  haveI := hF.prob
  unfold wtail
  rw [lift_real hF h0 h1 measurableSet_Ici]
  split_ifs with h
  · rw [show {x | max x (a + ε) ∈ Ici t} = Set.univ from by ext x; simp [h]]; simp
  · congr 1; ext x; simp [h]

theorem lift_floor : (liftLaw a ε F).real {a} = 0 := by
  rw [lift_real hF h0 h1 (measurableSet_singleton a)]
  have : {t | max t (a + ε) ∈ ({a} : Set ℝ)} = ∅ := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h; have := le_max_right t (a + ε); linarith
  rw [this]; simp

theorem lift_loss (hn : 1 ≤ n) (ha0 : 0 ≤ a) (ha1 : a < 1) (hlam : 0 < lam) (ℓ : Lottery a 1) (hKP : ℓ.KP = 0) :
    lotLoss n 1 a 1 lam ℓ F - (ℓ.KV.real (Ioc a (a + ε)) + ε) ≤ lotLoss n 1 a 1 lam ℓ (liftLaw a ε F) := by
  haveI := hF.prob
  have hG := isLaw_lift hF h0 h1
  haveI := hG.prob
  haveI := reserve_prob ℓ hKP
  have tm : ∀ t, tail F t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨measureReal_nonneg, measureReal_le_one⟩
  have wm : ∀ t, wtail F t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hAle : ∀ q ∈ Set.Icc (0 : ℝ) 1, A n 1 q ≤ 1 := fun q hq => by
    have := A_monotoneOn (n := n) le_rfl hq ⟨zero_le_one, le_rfl⟩ hq.2
    rw [A_one hn] at this; simpa using this
  have hCle : ∀ q ∈ Set.Icc (0 : ℝ) 1, C n 1 q ≤ 1 := fun q hq => (C_le_A hq.1 hq.2).trans (hAle q hq)
  -- the benchmark does not fall
  have hBench : Bench n 1 F ≤ Bench n 1 (liftLaw a ε F) := by
    rw [Bench_eq hF ha1.le hn, Bench_eq hG ha1.le hn]
    refine add_le_add le_rfl (intervalIntegral.integral_mono_on ha1.le (intervalIntegrable_comp_tail F continuous_A _ _)
      (intervalIntegrable_comp_tail _ continuous_A _ _) fun t _ => ?_)
    refine A_monotoneOn le_rfl (tm t) ⟨measureReal_nonneg, measureReal_le_one⟩ ?_
    rw [tail_lift hF h0 h1]; split_ifs
    · exact (tm t).2
    · exact le_rfl
  -- revenue rises by little
  have hRV : ∀ s ∈ Set.Icc a 1, RV n 1 1 (liftLaw a ε F) s ≤
      RV n 1 1 F s + ((Ioc a (a + ε)).indicator (fun _ => 1) s + ε) := by
    intro s hs
    unfold RV
    have e1 : s * A n 1 (wtail (liftLaw a ε F) s) ≤ s * A n 1 (wtail F s) + (Ioc a (a + ε)).indicator (fun _ => 1) s := by
      have hs0 := ha0.trans hs.1
      rw [wtail_lift hF h0 h1]
      split_ifs with h
      · rcases hs.1.eq_or_lt with h2 | h2
        · rw [← h2, wtail_eq_one_of_le hF le_rfl, Set.indicator_of_notMem (by simp)]; simp
        · rw [Set.indicator_of_mem (show s ∈ Ioc a (a + ε) from ⟨h2, h⟩), A_one hn]
          have h3 := mul_nonneg hs0 (A_nonneg (n := n) (k := 1) (wm s).1 (wm s).2)
          push_cast; linarith [hs.2]
      · rw [Set.indicator_of_notMem fun h' => h h'.2, add_zero]
    have i1 := intervalIntegrable_comp_tail (liftLaw a ε F) (continuous_C (n := n) (k := 1)) s 1
    have i2 := intervalIntegrable_comp_tail F (continuous_C (n := n) (k := 1)) s 1
    have e2 : ∫ t in s..1, C n 1 (tail (liftLaw a ε F) t) ≤ (∫ t in s..1, C n 1 (tail F t)) + ε := by
      have i3 : IntervalIntegrable ((Ioo a (a + ε)).indicator fun _ => (1 : ℝ)) volume s 1 :=
        ((integrable_indicator_iff measurableSet_Ioo).2 (by simp)).intervalIntegrable
      have h3 : ∫ t in s..1, C n 1 (tail (liftLaw a ε F) t) ≤
          ∫ t in s..1, (C n 1 (tail F t) + (Ioo a (a + ε)).indicator (fun _ => (1 : ℝ)) t) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hs.2 i1 (i2.add i3) fun t ht => ?_
        rw [tail_lift hF h0 h1]
        split_ifs with h
        · rw [Set.indicator_of_mem (show t ∈ Ioo a (a + ε) from ⟨hs.1.trans_lt ht.1, h⟩)]
          linarith [hCle 1 ⟨zero_le_one, le_rfl⟩, C_nonneg (n := n) (k := 1) (tm t).1 (tm t).2]
        · exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      refine h3.trans ?_
      rw [intervalIntegral.integral_add i2 i3]
      refine add_le_add le_rfl ?_
      rw [intervalIntegral.integral_of_le hs.2]
      refine (setIntegral_le_integral ((integrable_indicator_iff measurableSet_Ioo).2 (by simp))
        (Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) _)).trans ?_
      rw [integral_indicator_const _ measurableSet_Ioo]
      simp [measureReal_def, h0.le]
    linarith
  have iR : ∀ G : Measure ℝ, IsProbabilityMeasure G → Integrable (RV n 1 1 G) ℓ.KV := fun G hG => by
    have h1 := (integrable_wtail_comp ℓ.suppV G (continuous_A (n := n) (k := 1)) 0).add
      (integrable_tail_integral (n := n) (k := 1) ℓ.suppV G)
    exact h1.congr (Eventually.of_forall fun s => by simp [RV])
  have iI : Integrable ((Ioc a (a + ε)).indicator fun _ => (1 : ℝ)) ℓ.KV :=
    (integrable_const _).indicator measurableSet_Ioc
  have hI := integral_mono_ae (iR _ inferInstance) ((iR F inferInstance).add (iI.add (integrable_const ε)))
    (ℓ.suppV.mono fun s hs => hRV s hs)
  have hI2 : ∫ s, ((RV n 1 1 F : ℝ → ℝ) + (((Ioc a (a + ε)).indicator (fun _ => (1 : ℝ)) : ℝ → ℝ) + fun _ => ε) : ℝ → ℝ) s ∂ℓ.KV =
      ∫ s, RV n 1 1 F s ∂ℓ.KV + (ℓ.KV.real (Ioc a (a + ε)) + ε) := by
    rw [integral_add' (iR F inferInstance) (iI.add (integrable_const ε)), integral_add' iI (integrable_const ε),
      integral_indicator_const _ measurableSet_Ioc]
    simp
  have hI3 : ∫ s, RV n 1 1 (liftLaw a ε F) s ∂ℓ.KV ≤ ∫ s, RV n 1 1 F s ∂ℓ.KV + (ℓ.KV.real (Ioc a (a + ε)) + ε) := by
    rw [← hI2]; exact hI
  unfold lotLoss
  rw [hKP, integral_zero_measure, integral_zero_measure]
  have := mul_le_mul_of_nonneg_left hBench hlam.le
  linarith

end lift

/-- Loss of the generous auction. -/
theorem loss_gen (ha0 : 0 ≤ a) (ha1 : a < 1) (hn : 2 ≤ n) (ℓ : Lottery a 1) (hKP : ℓ.KP = 0) {F : Measure ℝ}
    (hF : IsLaw a 1 F) :
    loss lam (genAuction ha0 ha1.le hn ℓ).toMechanism F =
      ((lotLoss n 1 a 1 lam ℓ F - n * F.real {a} ^ (n - 1) *
        (ℓ.KV.real (Ioc a 1) * (a * (1 - F.real {a} + F.real {a} / n)) -
          ∫ s in Ioc a 1, s * wtail F s ∂ℓ.KV) : ℝ) : EReal) := by
  unfold loss
  rw [Rev_gen ha0 ha1 hn ℓ hKP hF, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  unfold lotLoss
  rw [hKP, integral_zero_measure]; ring

/-- **The generous version is never better in the worst case** than the ordinary auction with the same
reserve distribution. -/
theorem gen_ge_ordinary (ha0 : 0 ≤ a) (ha1 : a < 1) (hn : 2 ≤ n) (hlam : 0 < lam) (ℓ : Lottery a 1) (hKP : ℓ.KP = 0) :
    worstLoss lam (lotteryAuction (n := n) (k := 1) ha0 ha1.le (by omega) ℓ).toMechanism ≤
      worstLoss lam (genAuction ha0 ha1.le hn ℓ).toMechanism := by
  haveI := reserve_prob ℓ hKP
  refine iSup₂_le fun F hF => ?_
  rw [loss_lottery ha0 ha1.le (by omega) ℓ lam hF]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  rw [EReal.coe_lt_coe_iff] at hz
  -- choose a small shift
  have hlim : Tendsto (fun r => ℓ.KV (Ioc a r)) (𝓝[>] a) (𝓝 (ℓ.KV (⋂ r > a, Ioc a r))) :=
    tendsto_measure_biInter_gt (fun r _ => measurableSet_Ioc.nullMeasurableSet)
      (fun i j _ hij => Set.Ioc_subset_Ioc_right hij) ⟨a + 1, by simp, measure_ne_top _ _⟩
  have he : (⋂ r > a, Ioc a r) = (∅ : Set ℝ) := by
    ext x; simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : a < x
    · exact ⟨(a + x) / 2, by simp; linarith, fun h => by linarith [h.2]⟩
    · exact ⟨a + 1, by simp, fun h => hx h.1⟩
  rw [he, measure_empty] at hlim
  set η := (lotLoss n 1 a 1 lam ℓ F - z) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have h1 : ∀ᶠ r in 𝓝[>] a, ℓ.KV (Ioc a r) < ENNReal.ofReal η := hlim.eventually_lt_const (by simpa using hη0)
  have h2 : ∀ᶠ r in 𝓝[>] a, r < min 1 (a + η) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min ha1 (by linarith)))
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hr3' : a < r := hr3
  have hr4 := lt_min_iff.1 hr2
  have e0 : 0 < r - a := by linarith
  have e1 : r - a < 1 - a := by linarith [hr4.1]
  have h3 := lift_loss (n := n) (lam := lam) hF e0 e1 (by omega) ha0 ha1 hlam ℓ hKP
  rw [add_sub_cancel] at h3
  have h4 : ℓ.KV.real (Ioc a r) < η := by
    rw [measureReal_def]; exact (ENNReal.toReal_lt_of_lt_ofReal hr1)
  have hG := isLaw_lift hF e0 e1
  refine le_trans ?_ (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam _ F) _ hG)
  rw [loss_gen ha0 ha1 hn ℓ hKP hG, lift_floor hF e0 e1, zero_pow (by omega), EReal.coe_le_coe_iff]
  linarith [hr4.2]

/-! ### Second-order expansion toward a two-point law -/

/-- Move a fraction `ε` of `F` to the two-point law with weights `θ` on `t₁` and `1-θ` on `t₂`. -/
noncomputable def mix2 (θ ε : ℝ) (F : Measure ℝ) (t₁ t₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal θ • mix ε F t₁ + ENNReal.ofReal (1 - θ) • mix ε F t₂

section mix2
variable {a b θ t₁ t₂ : ℝ} {F : Measure ℝ} (hF : IsLaw a b F) (h1 : t₁ ∈ Set.Icc a b) (h2 : t₂ ∈ Set.Icc a b)
  (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
include hF h1 h2 hθ hε

theorem mix2_real (S : Set ℝ) :
    (mix2 θ ε F t₁ t₂).real S = θ * (mix ε F t₁).real S + (1 - θ) * (mix ε F t₂).real S := by
  haveI := (isLaw_mix hF h1 hε.1 hε.2).prob
  haveI := (isLaw_mix hF h2 hε.1 hε.2).prob
  haveI : IsFiniteMeasure (ENNReal.ofReal θ • mix ε F t₁) := Measure.smul_finite _ (by simp)
  haveI : IsFiniteMeasure (ENNReal.ofReal (1 - θ) • mix ε F t₂) := Measure.smul_finite _ (by simp)
  unfold mix2
  rw [measureReal_add_apply, measureReal_def, measureReal_def, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hθ.1, ENNReal.toReal_ofReal (by linarith [hθ.2])]
  rfl

theorem isLaw_mix2 : IsLaw a b (mix2 θ ε F t₁ t₂) := by
  have l1 := isLaw_mix hF h1 hε.1 hε.2
  have l2 := isLaw_mix hF h2 hε.1 hε.2
  haveI := l1.prob
  haveI := l2.prob
  refine ⟨⟨?_⟩, ?_⟩
  · unfold mix2
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hθ.1 (by linarith [hθ.2])]
    simp
  · unfold mix2
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, l1.supp, l2.supp]; simp

theorem mix2_expand_term {μ : Measure ℝ} [IsFiniteMeasure μ] {w f φ : ℝ → ℝ} {E : ℝ → Set ℝ} {W : ℝ}
    (hw : Measurable w) (hW : ∀ᵐ z ∂μ, |w z| ≤ W) (hf : Continuous f)
    (hφ : Continuous φ) (hE : GoodE E) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ q' ∈ Set.Icc (0 : ℝ) 1,
      |f q' - f q - (q' - q) * φ q| ≤ C * (q' - q) ^ 2) :
    |∫ z, w z * f ((mix2 θ ε F t₁ t₂).real (E z)) ∂μ - ∫ z, w z * f (F.real (E z)) ∂μ -
      ε * (θ * vt μ w φ E F t₁ + (1 - θ) * vt μ w φ E F t₂)| ≤ W * C * μ.real univ * ε ^ 2 := by
  haveI := hF.prob
  haveI := (isLaw_mix2 hF h1 h2 hθ hε).prob
  have i1 := integrable_term hw hW hf hE (mix2 θ ε F t₁ t₂)
  have i2 := integrable_term hw hW hf hE F
  have i4 := (integrable_vt hw hW hφ hE F t₁).const_mul θ
  have i5 := (integrable_vt hw hW hφ hE F t₂).const_mul (1 - θ)
  have i3 : Integrable (fun z => ε * ((fun z => θ * (w z * φ (F.real (E z)) *
      ((E z).indicator (fun _ => 1) t₁ - F.real (E z)))) z +
      (fun z => (1 - θ) * (w z * φ (F.real (E z)) * ((E z).indicator (fun _ => 1) t₂ - F.real (E z)))) z)) μ :=
    (i4.add i5).const_mul ε
  have e0 : ε * (θ * vt μ w φ E F t₁ + (1 - θ) * vt μ w φ E F t₂) =
      ∫ z, ε * ((fun z => θ * (w z * φ (F.real (E z)) * ((E z).indicator (fun _ => 1) t₁ - F.real (E z)))) z +
        (fun z => (1 - θ) * (w z * φ (F.real (E z)) * ((E z).indicator (fun _ => 1) t₂ - F.real (E z)))) z) ∂μ := by
    rw [integral_const_mul, integral_add i4 i5, integral_const_mul, integral_const_mul]; rfl
  have e00 : ∀ x y z : ℝ → ℝ, Integrable x μ → Integrable y μ → Integrable z μ →
      ∫ t, x t ∂μ - ∫ t, y t ∂μ - ∫ t, z t ∂μ = ∫ t, (x t - y t - z t) ∂μ := fun x y z hx hy hz =>
    (integral_sub_sub hx hy hz).symm
  rw [e0, e00 _ _ _ i1 i2 i3]
  have h9 : ∀ x : ℝ, x ≤ W * C * ε ^ 2 * μ.real univ → x ≤ W * C * μ.real univ * ε ^ 2 := fun x hx => by
    linarith
  refine h9 _ ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (C := W * C * ε ^ 2) ?_
  filter_upwards [hW] with z hz
  set q := F.real (E z)
  set δ₁ := (E z).indicator (fun _ => (1 : ℝ)) t₁ - q with hδ₁
  set δ₂ := (E z).indicator (fun _ => (1 : ℝ)) t₂ - q with hδ₂
  set δ := θ * δ₁ + (1 - θ) * δ₂ with hδ
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have e : (mix2 θ ε F t₁ t₂).real (E z) = q + ε * δ := by
    rw [mix2_real hF h1 h2 hθ hε, mix_real hF hε.1 hε.2 (hE.sec z), mix_real hF hε.1 hε.2 (hE.sec z)]
    simp only [hδ, hδ₁, hδ₂]; ring
  have hq' : q + ε * δ ∈ Set.Icc (0 : ℝ) 1 := e ▸ ⟨measureReal_nonneg, measureReal_le_one⟩
  have h3 := hC q hq _ hq'
  rw [e]
  have e2 : w z * f (q + ε * δ) - w z * f q - ε * (θ * (w z * φ q * δ₁) + (1 - θ) * (w z * φ q * δ₂)) =
      w z * (f (q + ε * δ) - f q - (q + ε * δ - q) * φ q) := by rw [hδ]; ring
  rw [e2, Real.norm_eq_abs, abs_mul]
  have hδ1 : |δ| ≤ 1 := by
    have d1 := abs_le.1 (dir_le F (E z) t₁)
    have d2 := abs_le.1 (dir_le F (E z) t₂)
    have t0 := hθ.1
    have t1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    rw [abs_le]; constructor <;> rw [hδ] <;>
      nlinarith [mul_le_mul_of_nonneg_left d1.1 t0, mul_le_mul_of_nonneg_left d1.2 t0,
        mul_le_mul_of_nonneg_left d2.1 t1, mul_le_mul_of_nonneg_left d2.2 t1]
  have h4 : (q + ε * δ - q) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_le_one_iff_abs_le_one] at hδ1
    have h5 : (q + ε * δ - q) ^ 2 = ε ^ 2 * δ ^ 2 := by ring
    rw [h5]; exact mul_le_of_le_one_right (sq_nonneg _) hδ1
  calc _ ≤ W * (C * ε ^ 2) := mul_le_mul hz (h3.trans (mul_le_mul_of_nonneg_left h4 hC0))
        (abs_nonneg _) ((abs_nonneg _).trans hz)
    _ = _ := by ring

end mix2

theorem lotLoss_expand2 {a b θ t₁ t₂ : ℝ} {k : ℕ} {F : Measure ℝ} (ℓ : Lottery a b) (hab : a ≤ b) (hkn : k ≤ n)
    (hF : IsLaw a b F) (h1 : t₁ ∈ Set.Icc a b) (h2 : t₂ ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K, 0 ≤ K ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      |lotLoss n k a b lam ℓ (mix2 θ ε F t₁ t₂) - lotLoss n k a b lam ℓ F -
        ε * (θ * lotVar n k a b lam ℓ F t₁ + (1 - θ) * lotVar n k a b lam ℓ F t₂)| ≤ K * ε ^ 2 := by
  obtain ⟨CA, hA0, hA⟩ := taylor_A (n := n) (k := k)
  obtain ⟨CC, hC0, hC⟩ := taylor_C (n := n) (k := k)
  obtain ⟨CP, hP0, hP⟩ := taylor_AP (n := n) (k := k)
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  refine ⟨|lam| * CA * (volume.restrict (Set.Ioc a b)).real univ +
    1 * CC * (volume.restrict (Set.Ioc a b)).real univ + max |a| |b| * CA * ℓ.KV.real univ +
    (b - a) * CP * ℓ.KP.real univ, by positivity, fun ε hε => ?_⟩
  rw [lotLoss_terms ℓ hab hkn hF, lotLoss_terms ℓ hab hkn (isLaw_mix2 hF h1 h2 hθ hε)]
  have e1 := mix2_expand_term hF h1 h2 hθ hε (μ := volume.restrict (Set.Ioc a b)) (w := fun _ => lam) (W := |lam|)
    measurable_const (Eventually.of_forall fun _ => le_rfl) continuous_A continuous_nD goodE_Ioi hA0 hA
  have e2 := mix2_expand_term hF h1 h2 hθ hε (μ := volume.restrict (Set.Ioc a b)) ℓ.cdf_mono.measurable (bd_cdf ℓ _)
    continuous_C continuous_dC goodE_Ioi hC0 hC
  have e3 := mix2_expand_term hF h1 h2 hθ hε measurable_id (bd_id ℓ) continuous_A continuous_nD goodE_Ici hA0 hA
  have e4 := mix2_expand_term hF h1 h2 hθ hε (measurable_id.sub_const a) (bd_sub ℓ) continuous_AP continuous_dAP goodE_Ici
    hP0 hP
  unfold lotVar
  simp only [id] at e1 e2 e3 e4 ⊢
  rw [abs_le] at e1 e2 e3 e4 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-! ### The impossibility theorem -/

/-- **From an earlier version of the paper.** For one unit and `a̲ < a < a₀`, every generous second-price auction, whatever its reserve
distribution, has worst loss strictly above the minimax loss over all standard mechanisms. -/
theorem no_generous_optimal (hn : 2 ≤ n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr : aLow n 1 lam < a) (haz : a < aZero n 1 lam) (ℓ : Lottery a 1) (hKP : ℓ.KP = 0) :
    value lam (standard n 1 a 1) < worstLoss lam (genAuction ha0 ha1.le hn ℓ).toMechanism := by
  have hk : 1 ≤ 1 := le_rfl
  have hkn : 1 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_contra hcon
  push Not at hcon
  rw [std_single hk hkn hlam ha0 ha1 rfl] at hcon
  obtain ⟨-, ⟨ℓ₀, hK0, hc0, -, -, -, -, -, huniq⟩, hval⟩ := theorem4 (n := n) hk hkn hlam ha0 ha1
  have hord := (gen_ge_ordinary ha0 ha1 hn hlam ℓ hKP).trans hcon
  have hmem : (lotteryAuction (n := n) ha0 ha1.le hkn.le ℓ).toMechanism ∈ randReserve n 1 a 1 :=
    ⟨ha0, ha1.le, hkn.le, _, hKP, rfl⟩
  have hopt : IsOptimal lam (randReserve n 1 a 1) (lotteryAuction (n := n) ha0 ha1.le hkn.le ℓ).toMechanism :=
    ⟨hmem, le_antisymm hord (iInf₂_le (f := fun M _ => worstLoss lam M) _ hmem)⟩
  have hKV := huniq ℓ hKP hopt
  -- the parameters
  have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
  set p := pR n 1 lam a
  set s := sR n 1 lam a
  have hKVH : ℓ.KV = H.lottery.KV := by
    rw [hKV]; exact reserve_ext hK0 H.lottery_KP fun t ht => by rw [hc0 t ht, H.lottery_cdf ht]
  have hpm : p ∈ Set.Ioo (pZero n 1 lam) 1 := (pR_mid hk hkn hlam ⟨hr, haz⟩).1
  have hp1 := hpm.2
  have hp0 := H.hp0
  obtain ⟨has, -⟩ := H.gap hp1
  have hy : p * s = a * gg n 1 p := by
    simp only [s]; rw [sR_mid ⟨hr, haz⟩]; exact mul_div_cancel₀ _ hp0.ne'
  have hL : ∀ F, lotLoss n 1 a 1 lam ℓ F = lotLoss n 1 a 1 lam H.lottery F := fun F => by
    unfold lotLoss; rw [hKVH, hKP, H.lottery_KP]
  have hF : IsLaw a 1 (gapLaw a p s) := H.isLaw
  haveI := hF.prob
  haveI := reserve_prob ℓ hKP
  have hVR : lotLoss n 1 a 1 lam ℓ (gapLaw a p s) = VR n 1 lam a := by
    rw [hL]; exact H.loss_eq.trans (VR_eq hk hkn hlam ha0 ha1).symm
  -- first variation vanishes at both atoms
  have hvar := (lotVar_worst (lam := lam) ℓ ha1.le hkn.le hF fun F' hF' => by
    rw [hL, hL]; exact (H.worst hF').1).2
  have hl : (gapLaw a p s).real {a} = 1 - p := gap_atom_floor H.has H.hs0 H.hs1 H.hp0 H.hp1 ha1
  have ho : (gapLaw a p s).real {1} = p * s := gap_atom_one H.has H.hs0 H.hs1 H.hp0 H.hp1 ha1
  have v1 : lotVar n 1 a 1 lam ℓ (gapLaw a p s) a = 0 := ae_atom hvar (by rw [hl]; linarith)
  have v2 : lotVar n 1 a 1 lam ℓ (gapLaw a p s) 1 = 0 := ae_atom hvar (by rw [ho]; exact H.y0)
  have ha' : a ∈ Set.Icc a 1 := ⟨le_rfl, ha1.le⟩
  have h1' : (1 : ℝ) ∈ Set.Icc a 1 := ⟨ha1.le, le_rfl⟩
  have hθ : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨K, hK0', hK⟩ := lotLoss_expand2 (lam := lam) ℓ ha1.le hkn.le hF ha' h1' hθ
  rw [v1, v2] at hK
  simp only [mul_zero, add_zero, sub_zero] at hK
  -- the reserve distribution above the floor
  set μ := ℓ.KV.restrict (Ioc a 1)
  have hμ : ∀ᵐ t ∂μ, t ∈ Set.Ioo s 1 := by
    have h2 : ∀ᵐ t ∂ℓ.KV, t = a ∨ t ∈ Set.Ioo s 1 := by
      rw [hKVH, H.lottery_has.eqV, ae_add_measure_iff]
      refine ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact Or.inl rfl) _, ?_⟩
      rw [ae_withDensity_iff (H.dens_measurable.ennreal_ofReal)]
      refine Eventually.of_forall fun t hne => Or.inr ?_
      by_contra h1; unfold resDens at hne; rw [if_neg h1] at hne; simp at hne
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem measurableSet_Ioc] with t h3 h4
    exact h3.resolve_left fun h => absurd h4.1 (by rw [h]; exact lt_irrefl _)
  have hmass : 0 < ℓ.KV.real (Ioc a 1) := by
    have h2 : ℓ.KV.real (Set.Iic a) = lam / h n 1 p := by
      have h3 := H.lottery_cdf (t := a) ha'
      unfold Lottery.cdf Kcdf at h3
      rw [if_pos has, H.lottery_KP, add_zero, ← hKVH] at h3; exact h3
    have hpz := pZero_spec (n := n) hk hkn hlam
    have h4 : lam < h n 1 p := by
      have := h_strictMonoOn (n := n) hk hkn ⟨hpz.1.1.le, hpz.1.2⟩ ⟨hp0.le, hp1⟩ hpm.1
      rwa [hpz.2] at this
    have h5 : lam / h n 1 p < 1 := (div_lt_one (hlam.trans h4)).2 h4
    have h6 : ℓ.KV.real (Set.Iic 1) = 1 := by
      have := Lottery.cdf_one ℓ
      unfold Lottery.cdf at this; rwa [hKP, add_zero] at this
    have h7 : ℓ.KV.real (Set.Iic 1) = ℓ.KV.real (Set.Iic a) + ℓ.KV.real (Ioc a 1) := by
      rw [← Set.Iic_union_Ioc_eq_Iic ha1.le, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
    linarith
  -- strict gain from the perturbation
  have iid' : Integrable (fun t : ℝ => t) μ := by
    refine Integrable.of_bound (C := 1) measurable_id.aestronglyMeasurable (hμ.mono fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (H.hs0.le.trans ht.1.le)]; exact ht.2.le
  have hμ0 : μ ≠ 0 := fun h => by
    have : μ.real Set.univ = 0 := by rw [h]; simp
    simp only [μ, measureReal_restrict_apply_univ] at this; linarith
  set g := ∫ t, (p * t - p * s) ∂μ
  have hg : 0 < g := by
    have hi : Integrable (fun t => p * t - p * s) μ := (iid'.const_mul p).sub (integrable_const _)
    rw [integral_pos_iff_support_of_nonneg_ae (hμ.mono fun t ht => by
      simp only [Pi.zero_apply]; nlinarith [ht.1]) hi]
    refine lt_of_lt_of_le ?_ (measure_mono_ae (s := Set.univ) (hμ.mono fun t ht _ => ?_))
    · exact (Measure.measure_univ_pos.2 hμ0)
    · have : 0 < p * t - p * s := by nlinarith [ht.1]
      exact this.ne'
  have hgg : gg n 1 p = 1 - (1 - p) + (1 - p) / n := by
    have := (gj_last_le_gg (n := n) hk hkn hp0 hp1).2.2 rfl
    rw [← this, gj_last hk]; push_cast; ring_nf
  set c := n * (1 - p) ^ (n - 1) * g
  have hc : 0 < c := mul_pos (mul_pos hn0 (pow_pos (by linarith) _)) hg
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ K * ε ^ 2 < c * ε := by
    refine ⟨min 1 (c / (2 * (K + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    set e := min 1 (c / (2 * (K + 1)))
    have he0 : 0 < e := lt_min one_pos (by positivity)
    have h1 : e * (2 * (K + 1)) ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : K * e < c := by nlinarith
    calc K * e ^ 2 = (K * e) * e := by ring
      _ < c * e := mul_lt_mul_of_pos_right h2 he0
  have hεm : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0.le, hε1⟩
  set F' := mix2 (1 - p) ε (gapLaw a p s) a 1
  have hF' : IsLaw a 1 F' := isLaw_mix2 hF ha' h1' hθ hεm
  have hfl : F'.real {a} = 1 - p := by
    rw [mix2_real hF ha' h1' hθ hεm, mix_real hF hε0.le hε1 (measurableSet_singleton a),
      mix_real hF hε0.le hε1 (measurableSet_singleton a), hl]
    simp [ha1.ne']; ring
  have hwt : ∀ t ∈ Set.Ioo s 1, wtail F' t = p * s / t + ε * (p - p * s / t) := fun t ht => by
    unfold wtail
    rw [mix2_real hF ha' h1' hθ hεm, mix_real hF hε0.le hε1 measurableSet_Ici, mix_real hF hε0.le hε1 measurableSet_Ici]
    have := wtail_gap_high H.has H.hs0 H.hs1 H.hp0 H.hp1 (has.trans ht.1) ht.1.le ht.2.le
    unfold wtail at this
    rw [this, Set.indicator_of_notMem (by simpa using has.trans ht.1), Set.indicator_of_mem (by simpa using ht.2.le)]
    ring
  have hint : ∫ t in Ioc a 1, t * wtail F' t ∂ℓ.KV = ℓ.KV.real (Ioc a 1) * (p * s) + ε * g := by
    have h2 : ∫ t in Ioc a 1, t * wtail F' t ∂ℓ.KV = ∫ t, (p * s + ε * (p * t - p * s)) ∂μ := by
      refine integral_congr_ae (hμ.mono fun t ht => ?_)
      beta_reduce
      rw [hwt t ht]
      have : t ≠ 0 := (H.hs0.trans ht.1).ne'
      field_simp
    have hi : Integrable (fun t => p * t - p * s) μ := (iid'.const_mul p).sub (integrable_const _)
    have hcm : ∫ t, ε * (p * t - p * s) ∂μ = ε * g := integral_const_mul _ _
    rw [h2, integral_add (integrable_const _) (hi.const_mul ε), hcm, integral_const]
    simp only [μ, measureReal_restrict_apply_univ, smul_eq_mul]
  have h1 : loss lam (genAuction ha0 ha1.le hn ℓ).toMechanism F' ≤ ((VR n 1 lam a : ℝ) : EReal) :=
    (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam (genAuction ha0 ha1.le hn ℓ).toMechanism F) F' hF').trans
      (hcon.trans hval.le)
  rw [loss_gen ha0 ha1 hn ℓ hKP hF', hfl, hint, EReal.coe_le_coe_iff, ← hgg, ← hy] at h1
  have h2 := (abs_le.1 (hK ε hεm)).1
  rw [hVR] at h2
  have h3 : n * (1 - p) ^ (n - 1) * (ℓ.KV.real (Ioc a 1) * (p * s) - (ℓ.KV.real (Ioc a 1) * (p * s) + ε * g)) = -(c * ε) := by
    simp only [c]; ring
  rw [h3] at h1
  linarith

end RMUA
