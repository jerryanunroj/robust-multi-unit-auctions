import RobustMultiUnitAuctions.Theorem2
import RobustMultiUnitAuctions.KnownLaw

/-!
# Regular distributions (the fourth feature in Section 3.3)

A law is regular if its revenue curve `q ↦ q·F⁻¹(1-q)` is concave. This is the standard definition for laws that can have
atoms, and for a positive density it says that the virtual value is nondecreasing. The worst case `F⋆` is regular in every regime, so the
same auction stays optimal, with the same value, when only regular laws are allowed.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {lam a x c : ℝ}

/-- Regularity through the concavity of the revenue curve in the quantile. -/
def IsRegular (a : ℝ) (F : Measure ℝ) : Prop := ConcaveOn ℝ (Set.Ioo 0 1) fun q => q * vq F a q

/-- The quantile function of the shifted equal-revenue law. -/
theorem vq_erLaw (hx : 0 < x) (hx1 : x < 1) (hc : c < 1) (ha : a ≤ erU x c) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    vq (erLaw x c) a q = min 1 (c + (1 - c) * x / q) := by
  set m := min 1 (c + (1 - c) * x / q) with hm
  have h1c := sub_pos.2 hc
  have hum : erU x c ≤ m := by
    refine le_min (erU_le_one hx1.le hc) ?_
    unfold erU
    have : (1 - c) * x ≤ (1 - c) * x / q := by
      rw [le_div_iff₀ hq.1]; nlinarith [mul_pos h1c hx, hq.2]
    linarith
  have hdm := ha.trans hum
  have hm1 : m ≤ 1 := min_le_left _ _
  have hcu := c_lt_erU hx hc
  unfold vq
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m)]
  · have e1 : ∫ t in a..m, (if q < tail (erLaw x c) t then (1 : ℝ) else 0) = ∫ _t in a..m, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h0 : ∀ᵐ t : ℝ, t ≠ m := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with t ht0 ht
      rw [uIoc_of_le hdm] at ht
      have htm : t < m := lt_of_le_of_ne ht.2 ht0
      refine if_pos ?_
      rcases le_total t (erU x c) with h | h
      · rw [tail_erLaw_low hx hx1.le hc h (htm.trans_le hm1)]; exact hq.2
      · rw [tail_erLaw_high hx hx1.le hc h (htm.trans_le hm1), lt_div_iff₀ (by linarith)]
        have h3 := htm.trans_le (min_le_right _ _)
        have h4 : t - c < (1 - c) * x / q := by linarith
        rw [lt_div_iff₀ hq.1] at h4; linarith
    have e2 : ∫ t in m..1, (if q < tail (erLaw x c) t then (1 : ℝ) else 0) = ∫ _t in m..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h0 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with t ht0 ht
      rw [uIoc_of_le hm1] at ht
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 ht0
      refine if_neg (not_lt.2 ?_)
      have hmt : c + (1 - c) * x / q < t := by
        rcases min_lt_iff.1 ht.1 with h | h
        · exact absurd h (not_lt.2 ht.2)
        · exact h
      rw [tail_erLaw_high hx hx1.le hc (hum.trans ht.1.le) ht1, div_le_iff₀ (by linarith [hum.trans ht.1.le])]
      have h4 : (1 - c) * x / q < t - c := by linarith
      rw [div_lt_iff₀ hq.1] at h4; linarith
    rw [e1, e2]; simp
  · haveI := (isLaw_erLaw hx hx1.le hc ha).prob; exact vq_int q a m
  · haveI := (isLaw_erLaw hx hx1.le hc ha).prob; exact vq_int q m 1

theorem isRegular_erLaw (hx : 0 < x) (hx1 : x < 1) (hc : c < 1) (ha : a ≤ erU x c) : IsRegular a (erLaw x c) := by
  have h1 : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) fun q : ℝ => q := concaveOn_id (convex_Ioo _ _)
  have h2 : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) fun q : ℝ => c * q + (1 - c) * x := by
    refine ⟨convex_Ioo _ _, fun p _ q _ α β _ _ hαβ => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination ((1 - c) * x) * hαβ
  refine (h1.inf h2).congr fun q hq => ?_
  change min q (c * q + (1 - c) * x) = _
  rw [vq_erLaw hx hx1 hc ha hq, mul_min_of_nonneg _ _ hq.1.le]
  congr 1
  · ring
  · have := hq.1.ne'; field_simp

/-- The virtual value of `F⋆` is the constant `c<1` below the highest value: with the survival function `q(t)=(1-c)x/(t-c)` on `[u,1)`,
`t - q(t)/(-q'(t)) = c`. At the highest value, an atom, it equals the value `1`. -/
theorem virtual_erLaw {t : ℝ} (hx : 0 < x) (hc : c < 1) (hd : erU x c < t) (h1 : t < 1) (hx1 : x < 1) :
    HasDerivAt (tail (erLaw x c)) (-((1 - c) * x / (t - c) ^ 2)) t ∧
      t - tail (erLaw x c) t / ((1 - c) * x / (t - c) ^ 2) = c := by
  have hcu := c_lt_erU hx hc
  have htc : t - c ≠ 0 := by linarith
  have h1c := sub_pos.2 hc
  constructor
  · have h : HasDerivAt (fun z => (1 - c) * x / (z - c)) (-((1 - c) * x / (t - c) ^ 2)) t := by
      refine (((hasDerivAt_id t).sub_const c).inv htc |>.const_mul ((1 - c) * x)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
      · simp only [id]; ring
      · exact Eventually.of_forall fun z => by simp [div_eq_mul_inv]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hd h1] with z hz
    exact tail_erLaw_high hx hx1.le hc hz.1.le hz.2
  · rw [tail_erLaw_high hx hx1.le hc hd.le h1]
    have : (1 - c) * x ≠ 0 := (mul_pos h1c hx).ne'
    field_simp; ring

/-- **Knowing that the distribution is regular does not help the seller.** `F⋆` is regular, and for every family of laws that contains it,
in particular for all regular laws, the auction of Theorem 1 is optimal with the same minimax `λ`-regret. -/
theorem regular_no_help (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {S : Set ℝ} (hS : FormatRule n k lam (xOpt n k lam a) (cOpt n k lam a) S) :
    let M := (Mstar hk hkn hlam ha0 ha1 hS).toMechanism
    let V : EReal := ((Vopt n k lam a : ℝ) : EReal)
    IsRegular a (Fstar n k lam a) ∧
    ∀ 𝓖 : Set (Measure ℝ), 𝓖 ⊆ Laws a 1 → Fstar n k lam a ∈ 𝓖 →
      (⨆ F ∈ 𝓖, loss lam M F) = V ∧ (⨅ M' : Mechanism n k a 1, ⨆ F ∈ 𝓖, loss lam M' F) = V := by
  intro M V
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  refine ⟨isRegular_erLaw H.hx H.hx1 H.hc H.ha, fun 𝓖 h1 h2 => ?_⟩
  obtain ⟨-, h3, h4, -, h5, -⟩ := theorem1 hk hkn hlam ha0 ha1 hS
  have e : (⨆ F ∈ 𝓖, loss lam M F) = V :=
    le_antisymm (iSup₂_le fun F hF => h4 F (h1 hF)) (h3.ge.trans (le_iSup₂ (f := fun F (_ : F ∈ 𝓖) => loss lam M F) _ h2))
  refine ⟨e, le_antisymm ((iInf_le _ M).trans e.le) (le_iInf fun M' => ?_)⟩
  exact (h5 M').trans (le_iSup₂ (f := fun F (_ : F ∈ 𝓖) => loss lam M' F) _ h2)

end RMUA
