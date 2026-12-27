import RobustMultiUnitAuctions.Layer
import RobustMultiUnitAuctions.RevenueBound

/-!
# Lotteries with densities against the equal-revenue law

* `Lottery.ofDensities`: the lottery with a floor atom and two densities.
* `lotLoss_erLaw`: every threshold in the support earns the same revenue against `F⋆`.
* `Lottery.HasDensities.worst_of_control`: the first-order condition (A-8)`= 0` at the target
  tail makes `F⋆` the unique worst law.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b x c lam : ℝ}

/-! ### Building a lottery from densities -/

/-- The lottery with probability `β` on `Vick(a)` and densities `gV`, `gP` on `(a,b)`. -/
noncomputable def Lottery.ofDensities (hab : a ≤ b) (β : ℝ) (gV gP : ℝ → ℝ) (hβ : 0 ≤ β)
    (mV : Measurable gV) (mP : Measurable gP) (nnV : ∀ t, 0 ≤ gV t) (nnP : ∀ t, 0 ≤ gP t)
    (iV : IntegrableOn gV (Set.Ioo a b)) (iP : IntegrableOn gP (Set.Ioo a b))
    (h1 : β + ∫ t in a..b, (gV t + gP t) = 1) : Lottery a b where
  KV := ENNReal.ofReal β • Measure.dirac a +
    (volume.restrict (Set.Ioo a b)).withDensity fun t => ENNReal.ofReal (gV t)
  KP := (volume.restrict (Set.Ioo a b)).withDensity fun t => ENNReal.ofReal (gP t)
  prob := ⟨by
    haveI := isFinite_dens_part iV
    haveI := isFinite_dens_part iP
    haveI : IsFiniteMeasure (ENNReal.ofReal β • Measure.dirac a : Measure ℝ) :=
      Measure.smul_finite _ (by simp)
    rw [← ENNReal.toReal_eq_one_iff]
    change (_ : Measure ℝ).real _ = 1
    rw [measureReal_add_apply, measureReal_add_apply, real_dens_part mV nnV iV MeasurableSet.univ,
      real_dens_part mP nnP iP MeasurableSet.univ, Set.inter_univ, ← h1,
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_add iV iP,
      measureReal_def, Measure.smul_apply, measure_univ]
    simp [ENNReal.toReal_ofReal hβ]; ring⟩
  supp := by
    have hS : MeasurableSet (Set.Icc a b)ᶜ := measurableSet_Icc.compl
    have h2 : (volume.restrict (Set.Ioo a b)) (Set.Icc a b)ᶜ = 0 := by
      rw [Measure.restrict_apply hS]
      have : (Set.Icc a b)ᶜ ∩ Set.Ioo a b = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h3, h4⟩; exact h3 ⟨h4.1.le, h4.2.le⟩
      rw [this]; simp
    rw [Measure.add_apply, Measure.add_apply, withDensity_absolutelyContinuous _ _ h2,
      withDensity_absolutelyContinuous _ _ h2, Measure.smul_apply, Measure.dirac_apply' _ hS]
    simp [hab]

theorem Lottery.ofDensities_has (hab : a ≤ b) (β : ℝ) (gV gP : ℝ → ℝ) (hβ : 0 ≤ β)
    (mV : Measurable gV) (mP : Measurable gP) (nnV : ∀ t, 0 ≤ gV t) (nnP : ∀ t, 0 ≤ gP t)
    (iV : IntegrableOn gV (Set.Ioo a b)) (iP : IntegrableOn gP (Set.Ioo a b))
    (h1 : β + ∫ t in a..b, (gV t + gP t) = 1) :
    (Lottery.ofDensities hab β gV gP hβ mV mP nnV nnP iV iP h1).HasDensities β gV gP :=
  ⟨hβ, mV, mP, nnV, nnP, iV, iP, rfl, rfl⟩

/-! ### Revenue of each threshold against the equal-revenue law -/

/-- The target tail `q⋆(t)=(u-c)/(t-c)` on `[u,1]`. -/
noncomputable def qs (x c t : ℝ) : ℝ := (1 - c) * x / (t - c)

section er
variable (hx : 0 < x) (hx1 : x ≤ 1) (hc : c < 1)
include hx hc

theorem qs_u : qs x c (erU x c) = 1 := by
  have h2 : erU x c - c = (1 - c) * x := by unfold erU; ring
  rw [qs, h2, div_self (mul_ne_zero (sub_pos.2 hc).ne' hx.ne')]

omit hx in
theorem qs_one : qs x c 1 = x := by
  rw [qs, mul_div_cancel_left₀ _ (sub_pos.2 hc).ne']

theorem qs_pos {t : ℝ} (ht : erU x c ≤ t) : 0 < qs x c t :=
  div_pos (mul_pos (sub_pos.2 hc) hx) (sub_pos.2 ((c_lt_erU hx hc).trans_le ht))

theorem qs_strictAntiOn : StrictAntiOn (qs x c) (Set.Ici (erU x c)) := by
  intro s hs t _ hst
  have h1 : 0 < s - c := sub_pos.2 ((c_lt_erU hx hc).trans_le hs)
  exact div_lt_div_of_pos_left (mul_pos (sub_pos.2 hc) hx) h1 (by linarith)

theorem qs_mem {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : qs x c t ∈ Set.Ioo x 1 := by
  have hu := c_lt_erU hx hc
  constructor
  · have := qs_strictAntiOn hx hc ht.1.le (ht.1.trans ht.2).le ht.2
    rwa [qs_one hc] at this
  · rw [← qs_u hx hc]; exact qs_strictAntiOn hx hc (Set.mem_Ici.2 le_rfl) ht.1.le ht.1

theorem continuousOn_qs : ContinuousOn (qs x c) (Set.Ici (erU x c)) :=
  continuousOn_const.div (by fun_prop) fun _ ht =>
    (sub_pos.2 ((c_lt_erU hx hc).trans_le ht)).ne'

theorem hasDerivAt_qs {t : ℝ} (ht : erU x c ≤ t) :
    HasDerivAt (qs x c) (-(qs x c t) / (t - c)) t :=
  hasDerivAt_ratio ((c_lt_erU hx hc).trans_le ht)

include hx1

theorem erLaw_singleton {s : ℝ} (hs : s ≠ 1) : (erLaw x c).real {s} = 0 := by
  rw [integral_indicator_erLaw hx hx1 hc (measurableSet_singleton s)]
  have : ∫ t in (erU x c)..1, (1 - c) * x / (t - c) ^ 2 * ({s} : Set ℝ).indicator (fun _ => 1) t =
      0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0)]
    · simp
    · filter_upwards [Measure.ae_ne volume s] with t ht _
      simp [ht]
  rw [this]; simp [hs.symm]

theorem wtail_erLaw {s : ℝ} (hs : s ∈ Set.Icc (erU x c) 1) : wtail (erLaw x c) s = qs x c s := by
  haveI : IsProbabilityMeasure (erLaw x c) := ⟨erLaw_univ hx hx1 hc⟩
  have e : wtail (erLaw x c) s = (erLaw x c).real {s} + tail (erLaw x c) s := by
    unfold wtail tail
    rw [← Set.Ioi_union_left (a := s), Set.union_comm,
      measureReal_union (by simp) measurableSet_Ioi]
  rcases eq_or_lt_of_le hs.2 with h | h
  · subst h
    rw [e, erLaw_atom hx hx1 hc, tail_erLaw hx hx1 hc, if_neg (lt_irrefl _), qs_one hc, add_zero]
  · rw [e, erLaw_singleton hx hx1 hc h.ne, tail_erLaw_high hx hx1 hc hs.1 h, zero_add, qs]

theorem integral_C_erLaw {s : ℝ} (hs : s ∈ Set.Icc (erU x c) 1) :
    ∫ t in s..1, C n k (tail (erLaw x c) t) = (1 - c) * A n k x - (s - c) * A n k (qs x c s) := by
  have e2 : ∫ t in s..1, C n k (tail (erLaw x c) t) = ∫ t in s..1, C n k ((1 - c) * x / (t - c)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hs.2]
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
    rw [tail_erLaw_high hx hx1 hc (hs.1.trans ht.1.le) (lt_of_le_of_ne ht.2 ht1)]
  rw [e2, integral_C_ratio ((c_lt_erU hx hc).trans_le hs.1) hs.2,
    mul_div_cancel_left₀ _ (sub_pos.2 hc).ne', qs]

/-- Revenue of `Vick(s)` against the equal-revenue law. -/
theorem RV_erLaw {s : ℝ} (hs : s ∈ Set.Icc (erU x c) 1) :
    RV n k 1 (erLaw x c) s = c * A n k (qs x c s) + (1 - c) * A n k x := by
  rw [RV, wtail_erLaw hx hx1 hc hs, integral_C_erLaw hx hx1 hc hs]; ring

/-- Revenue of `Pool(s)` against the equal-revenue law, when the floor is `u`. -/
theorem RP_erLaw (hkn : k ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (erU x c) 1) :
    RP n k (erU x c) 1 (erLaw x c) s = c * k + (1 - c) * A n k x := by
  rw [RP, wtail_erLaw hx hx1 hc hs, integral_C_erLaw hx hx1 hc hs]
  have h1 := one_sub_mul_AP (k := k) hkn (qs x c s)
  have h0 : s - c ≠ 0 := (sub_pos.2 ((c_lt_erU hx hc).trans_le hs.1)).ne'
  have h2 : (s - c) * qs x c s = (1 - c) * x := by unfold qs; field_simp
  have h3 : s - erU x c = (s - c) * (1 - qs x c s) := by unfold erU; linear_combination h2
  have h4 : erU x c = c + (1 - c) * x := rfl
  rw [h3]
  linear_combination (s - c) * h1 + (k : ℝ) * h4 - (k : ℝ) * h2

/-- Loss of a lottery against `F⋆`: if Vickrey thresholds above the floor are used only at `c=0`, and
the pooling format only when `u=a`, the loss is `Ψ`. -/
theorem lotLoss_erLaw (hkn : k ≤ n) (ha : a ≤ erU x c) (ℓ : Lottery a 1)
    (hV : ∀ᵐ s ∂ℓ.KV, s ∈ Set.Icc (erU x c) 1 ∧ c * A n k (qs x c s) = c * k)
    (hP : ∀ᵐ s ∂ℓ.KP, s ∈ Set.Icc (erU x c) 1 ∧ a = erU x c) :
    lotLoss n k a 1 lam ℓ (erLaw x c) = psi n k lam x c := by
  have e1 : ∫ s, RV n k 1 (erLaw x c) s ∂ℓ.KV = ∫ _, (c * k + (1 - c) * A n k x) ∂ℓ.KV :=
    integral_congr_ae (hV.mono fun s hs => by beta_reduce; rw [RV_erLaw hx hx1 hc hs.1, hs.2])
  have e2 : ∫ s, RP n k a 1 (erLaw x c) s ∂ℓ.KP = ∫ _, (c * k + (1 - c) * A n k x) ∂ℓ.KP :=
    integral_congr_ae (hP.mono fun s hs => by
      beta_reduce; rw [hs.2, RP_erLaw hx hx1 hc hkn hs.1])
  have h1 : ℓ.KV.real univ + ℓ.KP.real univ = 1 := by
    rw [← measureReal_add_apply]; exact probReal_univ
  rw [lotLoss, Bench_erLaw hx hx1 hc hkn ha, e1, e2]
  simp only [integral_const, smul_eq_mul]
  rw [← add_mul, h1, psi]; ring

end er

/-! ### The control equation gives a unique worst law -/

theorem lamA_lt_one (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hne : q ≠ 1) : ell n k lam 0 0 0 q < ell n k lam 0 0 0 1 := by
  have := A_strictMonoOn hk (by omega : 1 ≤ n) hq ⟨zero_le_one, le_rfl⟩ (lt_of_le_of_ne hq.2 hne)
  simp only [ell, sub_zero, zero_mul]
  exact mul_lt_mul_of_pos_left this hlam

/-- **The saddle step.** If a lottery uses no threshold in `(a,u)`, and at almost every `t ∈ (u,1)`
its slope (A-8) vanishes at `q⋆(t)` with `G(t)>0`, then `F⋆` is the unique worst law. -/
theorem Lottery.HasDensities.worst_of_control {ℓ : Lottery a 1} {β : ℝ} {gV gP : ℝ → ℝ}
    (H : ℓ.HasDensities β gV gP) (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam)
    (hx : 0 < x) (hx1 : x ≤ 1) (hc : c < 1) (ha : a ≤ erU x c)
    (hlow : ∀ t ∈ Set.Ioo a (erU x c), gV t = 0 ∧ gP t = 0 ∧ ℓ.cdf t = 0)
    (hctl : ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)), 0 < ℓ.cdf t ∧
      slope n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (qs x c t) = 0)
    {F : Measure ℝ} (hF : IsLaw a 1 F) :
    lotLoss n k a 1 lam ℓ F ≤ lotLoss n k a 1 lam ℓ (erLaw x c) ∧
      (lotLoss n k a 1 lam ℓ F = lotLoss n k a 1 lam ℓ (erLaw x c) → F = erLaw x c) := by
  have hu := erU_le_one (c := c) hx1 hc
  refine H.worst_of_pointwise (ha.trans hu) hkn.le (isLaw_erLaw hx hx1 hc ha) ?_ hF
  rw [ae_restrict_iff' measurableSet_Ioo] at hctl ⊢
  filter_upwards [hctl, Measure.ae_ne volume (erU x c)] with t h1 hne ht q hq hqne
  rcases lt_or_gt_of_ne hne with h2 | h2
  · obtain ⟨e1, e2, e3⟩ := hlow t ⟨ht.1, h2⟩
    rw [tail_erLaw_low hx hx1 hc h2.le ht.2] at hqne ⊢
    rw [e1, e2, e3, mul_zero, mul_zero]
    exact lamA_lt_one hk hkn hlam hq hqne
  · obtain ⟨h3, h4⟩ := h1 ⟨h2, ht.2⟩
    have hq0 := qs_mem hx hc ⟨h2, ht.2⟩
    have e : tail (erLaw x c) t = qs x c t := tail_erLaw_high hx hx1 hc h2.le ht.2
    rw [e] at hqne ⊢
    exact ell_lt_of_slope_zero hk hkn (mul_nonneg (by linarith [ht.1]) (H.nnP t)) h3
      (hx.trans hq0.1) hq0.2 h4 hq hqne

end RMUA
