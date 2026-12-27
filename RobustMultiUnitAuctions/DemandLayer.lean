import RobustMultiUnitAuctions.DemandAverages2
import RobustMultiUnitAuctions.Control

/-!
# Lemma 3 for the averaged primitives (Appendix A.3)

The loss of a lottery is the average of its losses with `m` and `m+1` units under unit demand, so
the formula by price level and the saddle step carry over.
-/

namespace RMUA.Dem
open Finset MeasureTheory Set Filter Topology

variable {P : Par} {a b x c lam : ℝ}

/-- Second identity in (A-4). -/
theorem hasDerivAt_AP (P : Par) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasDerivAt (AP P) (P.n * D P q * (gam P q / (1 - q))) q := by
  refine (((RMUA.hasDerivAt_AP P.hmn.le (hn1 P) h1).const_mul (1 - P.θ)).add
    ((RMUA.hasDerivAt_AP (k := P.m + 1) P.hmn (hn1 P) h1).const_mul P.θ)).congr_deriv ?_
  have h2 : (1 - q) ≠ 0 := (sub_pos.2 h1).ne'
  have h3 := (D_pos P h0 h1).ne'
  unfold gam; field_simp; unfold J avg; ring

/-- `ℓ(q) = (λ-α)A(q) - β A_P(q) - K C(q)`; in the paper `α = t g_V(t)`, `β = (t-a) g_P(t)` and
`K = G(t)`. -/
noncomputable def ell (P : Par) (lam α β K q : ℝ) : ℝ :=
  (lam - α) * A P q - β * AP P q - K * C P q

/-- The normalized slope (A-8). -/
noncomputable def slope (P : Par) (lam α β K q : ℝ) : ℝ :=
  lam - α - β * (gam P q / (1 - q)) - K * h P q

variable {α β K : ℝ}

theorem continuous_ell : Continuous (ell P lam α β K) :=
  (((continuous_A P).const_mul _).sub ((continuous_AP P).const_mul _)).sub ((continuous_C P).const_mul _)

theorem hasDerivAt_ell {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasDerivAt (ell P lam α β K) (P.n * D P q * slope P lam α β K q) q := by
  refine ((((hasDerivAt_A P q).const_mul _).sub
    ((hasDerivAt_AP P h0 h1).const_mul _)).sub ((hasDerivAt_C P q).const_mul _)).congr_deriv ?_
  rw [← h_mul_D P h0 h1, slope]; ring

/-- The slope is strictly decreasing when `K>0`. -/
theorem slope_strictAntiOn (hβ : 0 ≤ β) (hK : 0 < K) :
    StrictAntiOn (slope P lam α β K) (Set.Ico 0 1) := by
  intro q hq z hz hqz
  have h1 := (gam_div_strictMonoOn P).monotoneOn hq hz hqz.le
  have h2 := h_strictMonoOn P hq hz hqz
  simp only at h1
  unfold slope
  nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_lt_mul_of_pos_left h2 hK]

theorem slope_antitoneOn (hβ : 0 ≤ β) (hK : 0 ≤ K) :
    AntitoneOn (slope P lam α β K) (Set.Ico 0 1) := by
  intro q hq z hz hqz
  have h1 := (gam_div_strictMonoOn P).monotoneOn hq hz hqz
  have h2 := (h_strictMonoOn P).monotoneOn hq hz hqz
  simp only at h1
  unfold slope
  nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_le_mul_of_nonneg_left h2 hK]

/-- If the slope vanishes at `q₀∈(0,1)`, then `q₀` is the unique global maximizer on `[0,1]`. -/
theorem ell_lt_of_slope_zero (hβ : 0 ≤ β) (hK : 0 < K) {q₀ : ℝ}
    (h0 : 0 < q₀) (h1 : q₀ < 1) (hs : slope P lam α β K q₀ = 0) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (hne : q ≠ q₀) : ell P lam α β K q < ell P lam α β K q₀ := by
  have hanti := slope_strictAntiOn (P := P) (lam := lam) (α := α) hβ hK
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : StrictMonoOn (ell P lam α β K) (Set.Icc 0 q₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_ell.continuousOn fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(hasDerivAt_ell hz.1.le (hz.2.trans h1)).deriv]
      have := hanti ⟨hz.1.le, hz.2.trans h1⟩ ⟨h0.le, h1⟩ hz.2
      rw [hs] at this
      exact mul_pos (mul_pos (n_pos P)
        (D_pos P hz.1.le (hz.2.trans h1))) this
    exact hm ⟨hq.1, h.le⟩ ⟨h0.le, le_rfl⟩ h
  · have hm : StrictAntiOn (ell P lam α β K) (Set.Icc q₀ 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_ell.continuousOn fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(hasDerivAt_ell (h0.trans hz.1).le hz.2).deriv]
      have := hanti ⟨h0.le, h1⟩ ⟨(h0.trans hz.1).le, hz.2⟩ hz.1
      rw [hs] at this
      exact mul_neg_of_pos_of_neg (mul_pos (n_pos P)
        (D_pos P (h0.trans hz.1).le hz.2)) this
    exact hm ⟨le_rfl, h1.le⟩ ⟨h.le, hq.2⟩ h


theorem ell_avg (q : ℝ) : ell P lam α β K q = avg P fun k => RMUA.ell P.n k lam α β K q := by
  unfold ell avg RMUA.ell A AP C avg; ring

/-- Loss of a lottery, per unit of demand. -/
noncomputable def lotLoss (P : Par) (a b lam : ℝ) (ℓ : Lottery a b) (F : Measure ℝ) : ℝ :=
  avg P fun k => RMUA.lotLoss P.n k a b lam ℓ F

/-- The bound `Ψ` for general `(x,c)`. -/
noncomputable def psi (P : Par) (lam x c : ℝ) : ℝ :=
  (lam - 1) * c * P.κ + (1 - c) * (lam * W P x - A P x)

theorem psi_avg : psi P lam x c = avg P fun k => RMUA.psi P.n k lam x c := by
  unfold psi avg RMUA.psi W A avg Par.κ; push_cast; ring

section dens
variable {ℓ : Lottery a b} {gV gP : ℝ → ℝ} (H : ℓ.HasDensities β gV gP)
include H

theorem intervalIntegrable_ell (hab : a ≤ b) (F : Measure ℝ) [IsProbabilityMeasure F] :
    IntervalIntegrable (fun t => ell P lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t))
      volume a b := by
  simp only [ell_avg]
  exact ((H.intervalIntegrable_ell hab F).const_mul _).add
    ((H.intervalIntegrable_ell hab F).const_mul _)

/-- Lemma 3 for the averaged primitives. -/
theorem layers (hab : a ≤ b) {F : Measure ℝ} (hF : IsLaw a b F) :
    lotLoss P a b lam ℓ F = P.κ * a * (lam - β - ∫ t in a..b, gP t) +
      ∫ t in a..b, ell P lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t) := by
  haveI := hF.prob
  have h1 := H.layers (lam := lam) hab P.hmn.le hF
  have h2 := H.layers (lam := lam) (k := P.m + 1) hab P.hmn hF
  have h3 : ∫ t in a..b, ell P lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t) =
      (1 - P.θ) * (∫ t in a..b, RMUA.ell P.n P.m lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t)) +
      P.θ * ∫ t in a..b, RMUA.ell P.n (P.m + 1) lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((H.intervalIntegrable_ell hab F).const_mul _)
        ((H.intervalIntegrable_ell hab F).const_mul _)]
    exact intervalIntegral.integral_congr fun t _ => ell_avg _
  push_cast at h2
  rw [h3]; unfold lotLoss avg Par.κ
  linear_combination (1 - P.θ) * h1 + P.θ * h2

/-- If at almost every price level the tail of `F₀` is the unique maximizer of the integrand, then
`F₀` is the unique worst law. -/
theorem worst_of_pointwise (hab : a ≤ b) {F₀ : Measure ℝ} (hF₀ : IsLaw a b F₀)
    (hmax : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ tail F₀ t →
      ell P lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) q <
        ell P lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F₀ t))
    {F : Measure ℝ} (hF : IsLaw a b F) :
    lotLoss P a b lam ℓ F ≤ lotLoss P a b lam ℓ F₀ ∧
      (lotLoss P a b lam ℓ F = lotLoss P a b lam ℓ F₀ → F = F₀) := by
  haveI := hF.prob
  haveI := hF₀.prob
  have hconv : ∀ f : ℝ → ℝ, ∫ t in a..b, f t = ∫ t in Set.Ioo a b, f t := fun f => by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  rw [layers H hab hF, layers H hab hF₀, hconv (fun t => ell P lam _ _ _ (tail F t)),
    hconv (fun t => ell P lam _ _ _ (tail F₀ t))]
  have i1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1
    (intervalIntegrable_ell H (P := P) (lam := lam) hab F)
  have i2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1
    (intervalIntegrable_ell H (P := P) (lam := lam) hab F₀)
  have hle : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      ell P lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F t) ≤
        ell P lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F₀ t) := by
    filter_upwards [hmax] with t ht
    by_cases h : tail F t = tail F₀ t
    · rw [h]
    · exact (ht _ (tail_mem F t) h).le
  refine ⟨by linarith [integral_mono_ae i1 i2 hle], fun heq => ?_⟩
  refine law_ext_ae hF hF₀ ?_
  have h0 := (integral_eq_iff_of_ae_le i1 i2 hle).1 (by linarith)
  filter_upwards [h0, hmax] with t h1 h2
  by_contra hne
  exact (h2 _ (tail_mem F t) hne).ne h1

end dens

/-- Loss of a lottery against `F⋆`. -/
theorem lotLoss_erLaw (hx : 0 < x) (hx1 : x ≤ 1) (hc : c < 1) (ha : a ≤ erU x c) (ℓ : Lottery a 1)
    (hV : ∀ᵐ s ∂ℓ.KV, s ∈ Set.Icc (erU x c) 1 ∧ (c = 0 ∨ qs x c s = 1))
    (hP : ∀ᵐ s ∂ℓ.KP, s ∈ Set.Icc (erU x c) 1 ∧ a = erU x c) :
    lotLoss P a 1 lam ℓ (erLaw x c) = psi P lam x c := by
  have key : ∀ k ≤ P.n, RMUA.lotLoss P.n k a 1 lam ℓ (erLaw x c) = RMUA.psi P.n k lam x c := by
    intro k hk
    refine RMUA.lotLoss_erLaw hx hx1 hc hk ha ℓ (hV.mono fun s hs => ⟨hs.1, ?_⟩) hP
    rcases hs.2 with h | h
    · rw [h]; ring
    · rw [h, RMUA.A_one hk]
  rw [psi_avg]; unfold lotLoss avg; simp only [key _ P.hmn.le, key _ P.hmn]

theorem lamA_lt_one (hlam : 0 < lam) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hne : q ≠ 1) : ell P lam 0 0 0 q < ell P lam 0 0 0 1 := by
  have := A_strictMonoOn P hq ⟨zero_le_one, le_rfl⟩ (lt_of_le_of_ne hq.2 hne)
  simp only [ell, sub_zero, zero_mul]
  exact mul_lt_mul_of_pos_left this hlam

/-- **The saddle step.** If a lottery uses no threshold in `(a,u)`, and at almost every `t ∈ (u,1)`
its slope (A-8) vanishes at `q⋆(t)` with `G(t)>0`, then `F⋆` is the unique worst law. -/
theorem worst_of_control {ℓ : Lottery a 1} {β : ℝ} {gV gP : ℝ → ℝ}
    (H : ℓ.HasDensities β gV gP) (hlam : 0 < lam)
    (hx : 0 < x) (hx1 : x ≤ 1) (hc : c < 1) (ha : a ≤ erU x c)
    (hlow : ∀ t ∈ Set.Ioo a (erU x c), gV t = 0 ∧ gP t = 0 ∧ ℓ.cdf t = 0)
    (hctl : ∀ᵐ t ∂(volume.restrict (Set.Ioo (erU x c) 1)), 0 < ℓ.cdf t ∧
      slope P lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (qs x c t) = 0)
    {F : Measure ℝ} (hF : IsLaw a 1 F) :
    lotLoss P a 1 lam ℓ F ≤ lotLoss P a 1 lam ℓ (erLaw x c) ∧
      (lotLoss P a 1 lam ℓ F = lotLoss P a 1 lam ℓ (erLaw x c) → F = erLaw x c) := by
  have hu := erU_le_one (c := c) hx1 hc
  refine worst_of_pointwise H (ha.trans hu) (isLaw_erLaw hx hx1 hc ha) ?_ hF
  rw [ae_restrict_iff' measurableSet_Ioo] at hctl ⊢
  filter_upwards [hctl, Measure.ae_ne volume (erU x c)] with t h1 hne ht q hq hqne
  rcases lt_or_gt_of_ne hne with h2 | h2
  · obtain ⟨e1, e2, e3⟩ := hlow t ⟨ht.1, h2⟩
    rw [tail_erLaw_low hx hx1 hc h2.le ht.2] at hqne ⊢
    rw [e1, e2, e3, mul_zero, mul_zero]
    exact lamA_lt_one hlam hq hqne
  · obtain ⟨h3, h4⟩ := h1 ⟨h2, ht.2⟩
    have hq0 := qs_mem hx hc ⟨h2, ht.2⟩
    have e : tail (erLaw x c) t = qs x c t := tail_erLaw_high hx hx1 hc h2.le ht.2
    rw [e] at hqne ⊢
    exact ell_lt_of_slope_zero (mul_nonneg (by linarith [ht.1]) (H.nnP t)) h3
      (hx.trans hq0.1) hq0.2 h4 hq hqne

end RMUA.Dem
