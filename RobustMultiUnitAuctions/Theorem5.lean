import RobustMultiUnitAuctions.Lemma4
import RobustMultiUnitAuctions.Theorem2
import RobustMultiUnitAuctions.Theorem3

/-!
# Theorem 5: standard mechanisms and common reserves
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a lam p s t : ℝ}

/-- `∑_{j<k} P_j(p)(a g_j(p)-y)=D(p)(a g(p)-y)`. -/
theorem sum_gj (hk : 1 ≤ k) (hkn : k ≤ n) (h0 : 0 ≤ p) (h1 : p < 1) (a y : ℝ) :
    ∑ j ∈ range k, binP (n - 1) j p * (a * gj n k j p - y) = D n k p * (a * gg n k p - y) := by
  have hD := (D_pos (n := n) hk h0 h1).ne'
  rw [gg_eq_sum hk hkn h0 h1, mul_sub, Finset.mul_sum, Finset.mul_sum]
  nth_rewrite 3 [D_eq_sum hkn hk]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- When every term is nonnegative, the bound of Lemma 4 equals the loss of the common reserve. -/
theorem stdLower_eq (hk : 1 ≤ k) (hkn : k ≤ n) (h0 : 0 ≤ p) (h1 : p < 1)
    (h : ∀ j < k, p * s ≤ a * gj n k j p) : stdLower n k lam a p s =
      lam * Wd n k a (p * s) p - A n k (p * s) - n * D n k p * (a * gg n k p - p * s) := by
  unfold stdLower
  rw [Finset.sum_congr rfl fun j hj => by
    rw [max_eq_left (sub_nonneg.2 (h j (Finset.mem_range.1 hj)))], sum_gj hk hkn h0 h1]
  ring

section main
variable (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam)
include hk hkn hlam

theorem aS_le_iff : aS n k lam ≤ a ↔ pZero n k lam ≤ a * gj n k (k - 1) (pZero n k lam) := by
  have hp := pZero_spec hk hkn hlam
  exact div_le_iff₀ (hp.1.1.trans (lt_gj_last hk hkn hp.1.2))

/-- **The gain condition `πr>a g_{k-1}(π)` of Section 6.2.** -/
theorem gaincond (hk1 : 1 < k) (ha1 : a < 1) (hr : aLow n k lam < a) (ha : a < aS n k lam) :
    a * gj n k (k - 1) (pR n k lam a) < pR n k lam a * sR n k lam a ∧ pR n k lam a < 1 := by
  have hp0 := pZero_spec hk hkn hlam
  have ha0 : 0 < a := (aLow_spec hk hkn hlam).1.1.trans hr
  rcases lt_or_ge a (aZero n k lam) with h | h
  · obtain ⟨h1, -⟩ := pR_mid hk hkn hlam ⟨hr, h⟩
    have hp : 0 < pR n k lam a := hp0.1.1.trans h1.1
    refine ⟨?_, h1.2⟩
    rw [sR_mid ⟨hr, h⟩, mul_div_cancel₀ _ hp.ne']
    exact mul_lt_mul_of_pos_left ((gj_last_le_gg hk hkn hp h1.2).2.1 hk1) ha0
  · rw [pR_high hk hkn hlam ha1 h, sR_high hk hkn hlam h, mul_one]
    exact ⟨not_le.1 fun h2 => not_le.2 ha ((aS_le_iff hk hkn hlam).2 h2), hp0.1.2⟩

variable (ha0 : 0 ≤ a) (ha1 : a < 1)
include ha0 ha1

/-- The strict upper comparison: `V_std<V_rand` for `1<k<n` and `a̲<a<a_s`. -/
theorem std_lt_rand (hk1 : 1 < k) (hr : aLow n k lam < a) (ha : a < aS n k lam) :
    value lam (standard n k a 1) < value lam (randReserve n k a 1) := by
  have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
  obtain ⟨h1, h2⟩ := gaincond hk hkn hlam hk1 ha1 hr ha
  obtain ⟨M, hM, -, η, hη, hF⟩ := H.improvement h2 ((aLow_spec hk hkn hlam).1.1.trans hr) h1
  rw [(theorem4 (n := n) hk hkn hlam ha0 ha1).2.2]
  refine lt_of_le_of_lt (iInf₂_le _ hM) (lt_of_le_of_lt (iSup₂_le hF) ?_)
  rw [H.loss_eq, ← VR_eq hk hkn hlam ha0 ha1, EReal.coe_lt_coe_iff]
  linarith

/-- For `a≥a_s` no standard mechanism improves on the no-reserve auction. -/
theorem std_high (ha : aS n k lam ≤ a) : ((Va n k lam a : ℝ) : EReal) ≤ value lam (standard n k a 1) := by
  have hp0 := pZero_spec hk hkn hlam
  have ha' := (aS_order hk hkn hlam).1.trans ha
  have h1 := (aS_le_iff hk hkn hlam).1 ha
  refine le_iInf₂ fun M hM => ?_
  refine le_trans (le_of_eq ?_) (lemma4 (s := 1) hk hkn.le hlam.le ha0 hp0.1.1 hp0.1.2.le ha1 le_rfl hM)
  rw [EReal.coe_eq_coe_iff, stdLower_eq hk hkn.le hp0.1.1.le hp0.1.2, ← VR_high hk hkn hlam ha0 ha1 ha',
    VR_eq hk hkn hlam ha0 ha1, pR_high hk hkn hlam ha1 ha', sR_high hk hkn hlam ha']
  intro j hj
  rw [mul_one]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ ha0)
  rcases eq_or_lt_of_le (by omega : j ≤ k - 1) with h | h
  · rw [h]
  · exact (gj_strictAnti hkn hp0.1.2 h (by omega)).le

theorem std_le_rand : value lam (standard n k a 1) ≤ value lam (randReserve n k a 1) :=
  value_mono (randReserve_subset hk)

theorem value_univ : value lam (univ : Set (Mechanism n k a 1)) = ((Vopt n k lam a : ℝ) : EReal) := by
  obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam ha1
  exact (theorem1 hk hkn hlam ha0 ha1 hS).2.2.2.2.2.1

/-- For `a≤a̲` the unrestricted optimum is a common reserve. -/
theorem std_low (h : a ≤ aLow n k lam) :
    value lam (univ : Set (Mechanism n k a 1)) = value lam (standard n k a 1) ∧
      value lam (standard n k a 1) = value lam (randReserve n k a 1) := by
  have h1 : value lam (univ : Set (Mechanism n k a 1)) = value lam (randReserve n k a 1) := by
    rw [value_univ hk hkn hlam ha0 ha1, (theorem4 (n := n) hk hkn hlam ha0 ha1).2.2,
      VR_low hk hkn hlam ha0 ha1 h]
  have h2 := std_le_rand hk hkn hlam ha0 ha1
  have h3 : value lam (univ : Set (Mechanism n k a 1)) ≤ value lam (standard n k a 1) :=
    value_mono (subset_univ _)
  exact ⟨le_antisymm h3 (h2.trans h1.ge), le_antisymm h2 (h1.ge.trans h3)⟩

theorem std_eq_high (ha : aS n k lam ≤ a) :
    value lam (standard n k a 1) = value lam (randReserve n k a 1) ∧
      value lam (randReserve n k a 1) = ((Va n k lam a : ℝ) : EReal) := by
  have ha' := (aS_order hk hkn hlam).1.trans ha
  have h1 : value lam (randReserve n k a 1) = ((Va n k lam a : ℝ) : EReal) := by
    rw [(theorem4 (n := n) hk hkn hlam ha0 ha1).2.2, VR_high hk hkn hlam ha0 ha1 ha']
  exact ⟨le_antisymm (std_le_rand hk hkn hlam ha0 ha1) (h1 ▸ std_high hk hkn hlam ha0 ha1 ha), h1⟩

/-- For a single unit, standard mechanisms do no better than a common random reserve. -/
theorem std_single (hk1 : k = 1) :
    value lam (standard n k a 1) = value lam (randReserve n k a 1) := by
  rcases le_or_gt a (aLow n k lam) with h | h
  · exact (std_low hk hkn hlam ha0 ha1 h).2
  have hS : aZero n k lam = aS n k lam := (aS_order hk hkn hlam).2.2.2 hk1
  rcases le_or_gt (aS n k lam) a with h2 | h2
  · exact (std_eq_high hk hkn hlam ha0 ha1 h2).1
  refine le_antisymm (std_le_rand hk hkn hlam ha0 ha1) (le_iInf₂ fun M hM => ?_)
  have hm : a ∈ Set.Ioo (aLow n k lam) (aZero n k lam) := ⟨h, by rwa [hS]⟩
  have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
  obtain ⟨h1, -⟩ := pR_mid hk hkn hlam hm
  have hp : 0 < pR n k lam a := H.hp0
  have hy : pR n k lam a * sR n k lam a = a * gg n k (pR n k lam a) := by
    rw [sR_mid hm, mul_div_cancel₀ _ hp.ne']
  have has := (H.gap h1.2).1
  rw [(theorem4 (n := n) hk hkn hlam ha0 ha1).2.2]
  refine le_trans (le_of_eq ?_) (lemma4 hk hkn.le hlam.le ha0 H.hp0 H.hp1 has H.hs1 hM)
  rw [EReal.coe_eq_coe_iff, stdLower_eq hk hkn.le hp.le h1.2, VR_eq hk hkn hlam ha0 ha1]
  intro j hj
  have hj0 : j = k - 1 := by omega
  rw [hy, hj0, (gj_last_le_gg hk hkn hp h1.2).2.2 hk1]

/-- No reserve is optimal in the standard class exactly when `a≥a_s`. -/
theorem std_noReserve_iff :
    IsOptimal lam (standard n k a 1) (vick n k ha0 ha1.le hkn.le a ⟨le_rfl, ha1.le⟩).toMechanism ↔
      aS n k lam ≤ a := by
  have hmemR : (vick n k ha0 ha1.le hkn.le a ⟨le_rfl, ha1.le⟩).toMechanism ∈ randReserve n k a 1 :=
    detReserve_subset (noReserve_subset (mem_noReserve_iff.2 ⟨ha0, ha1.le, hkn.le, rfl⟩))
  have hmem := randReserve_subset hk hmemR
  have hw := worstLoss_floor hk hkn hlam ha0 ha1
  constructor
  · intro h
    have h1 : value lam (standard n k a 1) = value lam (randReserve n k a 1) := by
      refine le_antisymm (std_le_rand hk hkn hlam ha0 ha1) ?_
      rw [← h.2]; exact iInf₂_le _ hmemR
    have h2 := (fixed_not_optimal hk hkn hlam ha0 ha1 _ ⟨hmemR, h.2.trans h1⟩).2
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le hk with hk1 | hk1
    · rw [(aS_order hk hkn hlam).2.2.2 hk1.symm] at h2; linarith
    · have ho := aZero_order (n := n) hk hkn hlam
      exact absurd h1 (std_lt_rand hk hkn hlam ha0 ha1 hk1
        (((ho.1.trans ho.2.1).trans ho.2.2.1).trans_le h2) hcon).ne
  · intro h
    have := std_eq_high hk hkn hlam ha0 ha1 h
    exact ⟨hmem, by rw [hw, this.1, this.2]⟩

/-- **Theorem 5 (separation of standard mechanisms and common reserves).** -/
theorem theorem5 :
    let V := value lam (univ : Set (Mechanism n k a 1))
    let VS := value lam (standard n k a 1)
    let VR := value lam (randReserve n k a 1)
    (k = 1 → VS = VR) ∧
    (1 < k →
      (a ≤ aLow n k lam → V = VS ∧ VS = VR) ∧
      (aLow n k lam < a → a < aS n k lam → V < VS ∧ VS < VR) ∧
      (aS n k lam ≤ a → V < VS ∧ VS = VR ∧ VR = ((Va n k lam a : ℝ) : EReal))) ∧
    (IsOptimal lam (standard n k a 1) (vick n k ha0 ha1.le hkn.le a ⟨le_rfl, ha1.le⟩).toMechanism ↔
      aS n k lam ≤ a) := by
  have ho := aZero_order (n := n) hk hkn hlam
  refine ⟨std_single hk hkn hlam ha0 ha1, fun hk1 => ⟨std_low hk hkn hlam ha0 ha1, fun h1 h2 =>
    ⟨theorem2_standard hk hkn hlam ha0 ha1 h1, std_lt_rand hk hkn hlam ha0 ha1 hk1 h1 h2⟩, fun h =>
    ⟨theorem2_standard hk hkn hlam ha0 ha1 ?_, std_eq_high hk hkn hlam ha0 ha1 h⟩⟩,
    std_noReserve_iff hk hkn hlam ha0 ha1⟩
  exact (((ho.1.trans ho.2.1).trans ho.2.2.1).trans_le (aS_order hk hkn hlam).1).trans_le h

end main

/-! ### The expected gain at the worst law (Section 6.2, Appendix D.2) -/

/-- **The gain from the new rule (Section 6.2)**, exactly and without the factor `β`: the expected gain of the modified floor action under `F_{p,s}`. -/
theorem gain_at_gap (ha0 : 0 ≤ a) (ha1 : a < 1) (hk : 1 ≤ k) (hkn : k < n) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hat : a < t) (hts : t < s) :
    ∫ v, gainR k t v ∂(iid n (gapLaw a p s)) =
      n * binP (n - 1) (k - 1) p * (p * t - a * gj n k (k - 1) p) := by
  have has : a ≤ s := (hat.trans hts).le
  have hF := isLaw_gap has hs0 hs1 hp0 hp1
  haveI := hF.prob
  have htb : t ≤ 1 := hts.le.trans hs1
  refine le_antisymm ?_ ?_
  · have hw := wtail_gap_low has hs0 hs1 hp0 hp1 hat hts.le
    have h := integral_cnt (n := n) (gapLaw a p s) (measurableSet_Ici (a := t)) (gainφ k a t)
    rw [show (gapLaw a p s).real (Ici t) = p from hw] at h
    rw [← binE_gainφ hk hkn p (t := t) (a := a), ← h]
    refine integral_mono_ae (integrable_gainR ha0 le_rfl hk hkn htb hF)
      (integrable_comp_cnt (gapLaw a p s) measurableSet_Ici (gainφ k a t)) (hF.ae_box.mono fun v hv => ?_)
    have h1 : a ≤ ordStat v (k + 1) := (ordStat_mem_Icc hv (by omega) (by omega)).1
    have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    beta_reduce
    unfold gainR gainφ
    split_ifs <;> nlinarith
  · refine le_of_forall_pos_le_add fun η hη => ?_
    set K : ℝ := k * (1 + 4 * n)
    have hK : 0 < K := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    obtain ⟨ε, h0, h1⟩ := exists_between (lt_min (sub_pos.2 hat) (div_pos hη hK))
    have h2 := gain_lower (t := t) ha0 le_rfl hk hkn htb h0 (h1.trans_le (min_le_left _ _)) ⟨hp0.le, hp1⟩ hF
      (by rw [tail_gap_low has hs0 hs1 hp0 hp1 (by linarith)
            (by linarith [h1.trans_le (min_le_left _ _)])]; linarith)
      (by rw [wtail_gap_low has hs0 hs1 hp0 hp1 hat hts.le]; linarith)
    have h3 : K * ε ≤ η := by
      have := (h1.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ hK] at this; linarith
    linarith

end RMUA
