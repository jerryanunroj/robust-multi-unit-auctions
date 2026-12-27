import RobustMultiUnitAuctions.RatioBounds
import RobustMultiUnitAuctions.ReserveStatics
import RobustMultiUnitAuctions.Tradeoff
import RobustMultiUnitAuctions.Theorem5

/-!
# Theorems 3, 4 and 5 as printed, and the numbers in Section 6

Theorems 3, 4 and 5 are proved in the files of the same name, the first two together with the explicit forms of Propositions C-1 and C-2. This file
restates them in the form of the main text. The last part gives the numbers in Section 6 for two units and three buyers.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {lam : ℝ}

/-- **Theorem 3 as printed.** There are a reserve `t_f∈(0,1)` and a cutoff `0<a_f<t_f`, both independent of `a`. For `a<a_f` the
unique best fixed reserve is `t_f`. For `a>a_f` it is no reserve. At `a=a_f` both are optimal, and only these. -/
theorem theorem3_printed (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    ∃ tf' ∈ Set.Ioo (0 : ℝ) 1, ∃ af : ℝ, 0 < af ∧ af < tf' ∧ ∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a < 1) (s : ℝ) (hs : s ∈ Set.Icc a 1),
      (a < af → (IsOptimal lam (detReserve n k a 1) (vick n k h0 h1.le hkn.le s hs).toMechanism ↔ s = tf')) ∧
      (af < a → (IsOptimal lam (detReserve n k a 1) (vick n k h0 h1.le hkn.le s hs).toMechanism ↔ s = a)) ∧
      (a = af → (IsOptimal lam (detReserve n k a 1) (vick n k h0 h1.le hkn.le s hs).toMechanism ↔ s = a ∨ s = tf')) := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := theorem3 (n := n) (k := k) (lam := lam) hk hkn hlam
  have h5 := h2.trans_le (min_le_left _ _)
  exact ⟨tf n k lam, ⟨h1.trans h5, h3⟩, aF n k lam, h1, h5, fun a ha0 ha1 s hs => (h4 a ha0 ha1).2.1 s hs⟩

/-- **Theorem 4 as printed.** The cutoff `a₀<1` exceeds `a_f` and `a̅`. For every `a` the reserve law `K` and the law `F` below are the
unique optimal reserve law and its unique worst case.
* For `a≤a̲`, `F=F⋆` and `V_R=V`.
* For `a̲<a<a₀` there are `β∈(0,1)`, `a<r<1` and `π₀<π<1` such that `K` puts mass `β` on the floor and no mass on `(a,r)`, its CDF is continuous on
  `[r,1]`, and `F=F_{π,r}`.
* For `a≥a₀`, `K` is the point mass at `a`, `F` has only the values `1`, with probability `π₀`, and `a`, and `V_R=V_a`.
Randomizing the reserve strictly improves on the best fixed reserve if and only if `a<a₀`. -/
theorem theorem4_printed (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    aF n k lam < aZero n k lam ∧ aHigh n k lam < aZero n k lam ∧ aZero n k lam < 1 ∧
    ∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a < 1),
      ∃ (ℓ : Lottery a 1) (F : Measure ℝ), ℓ.KP = 0 ∧ IsLaw a 1 F ∧
        (let M := (lotteryAuction h0 h1.le hkn.le ℓ).toMechanism
         IsOptimal lam (randReserve n k a 1) M ∧
         (∀ F' ∈ Laws a 1, loss lam M F' ≤ loss lam M F) ∧
         (∀ M' ∈ randReserve n k a 1, loss lam M F ≤ loss lam M' F) ∧
         loss lam M F = value lam (randReserve n k a 1) ∧
         (∀ F' ∈ Laws a 1, loss lam M F' = loss lam M F → F' = F) ∧
         ∀ ℓ' : Lottery a 1, ℓ'.KP = 0 →
          IsOptimal lam (randReserve n k a 1) (lotteryAuction (n := n) h0 h1.le hkn.le ℓ').toMechanism → ℓ'.KV = ℓ.KV) ∧
        (a ≤ aLow n k lam → F = Fstar n k lam a ∧
          value lam (randReserve n k a 1) = value lam (univ : Set (Mechanism n k a 1))) ∧
        (aLow n k lam < a → a < aZero n k lam → ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ Set.Ioo a 1, ∃ p ∈ Set.Ioo (pZero n k lam) 1,
          ℓ.KV.real {a} = β ∧ (∀ t ∈ Set.Icc a r, ℓ.cdf t = β) ∧ ContinuousOn ℓ.cdf (Set.Icc r 1) ∧ F = gapLaw a p r) ∧
        (aZero n k lam ≤ a → ℓ.KV = Measure.dirac a ∧ F = gapLaw a (pZero n k lam) 1 ∧
          value lam (randReserve n k a 1) = ((Va n k lam a : ℝ) : EReal)) ∧
        (value lam (randReserve n k a 1) < value lam (detReserve n k a 1) ↔ a < aZero n k lam) := by
  obtain ⟨-, -, -, t2, -, t4⟩ := theorem3 (n := n) (k := k) (lam := lam) hk hkn hlam
  have ho := aZero_order (n := n) hk hkn hlam
  refine ⟨t2.trans_le (min_le_right _ _), ho.2.1.trans ho.2.2.1, ho.2.2.2, fun a h0 h1 => ?_⟩
  obtain ⟨hF, ⟨ℓ, l1, l2, l3, l4, l5, l6, l7, l8⟩, hv⟩ := theorem4 (n := n) hk hkn hlam h0 h1
  have H := resHyp_table (n := n) hk hkn hlam h0 h1
  refine ⟨ℓ, FR n k lam a, l1, hF, ⟨l3, l4, l6, l5.trans hv.symm, fun F' hF' h => l7 F' hF' (h.trans l5), l8⟩, fun h => ?_, fun h h' => ?_, fun h => ?_,
    (t4 a h0 h1).2.2.2⟩
  · -- the low regime
    obtain ⟨e1, -, e3⟩ := table_low (a := a) hk hkn hlam h
    refine ⟨?_, ?_⟩
    · unfold FR Fstar
      rw [pR_low h, sR_low h, e1, e3]
      unfold gapLaw mix; simp
    · obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam h1
      rw [hv, VR_low hk hkn hlam h0 h1 h]
      obtain ⟨-, -, -, -, -, h6, -⟩ := theorem1 hk hkn hlam h0 h1 hS
      exact h6.symm
  · -- the middle regime
    have hmem : a ∈ Set.Ioo (aLow n k lam) (aZero n k lam) := ⟨h, h'⟩
    obtain ⟨hp, hroot⟩ := pR_mid hk hkn hlam hmem
    have hp0 : 0 < pR n k lam a := H.hp0
    have hlt := mid_root_lt hk hkn hlam hp hroot
    have hs1 : sR n k lam a < 1 := by rw [sR_mid hmem, div_lt_one hp0]; exact hlt
    have has := (H.gap hp.2).1
    obtain ⟨-, -, -, -, b0, b1, bm, -⟩ := random_reserve_statics (n := n) (k := k) (lam := lam) hk hkn hlam
    have hle : aLow n k lam ≤ aZero n k lam := (h.trans h').le
    have c0 := bm ⟨le_rfl, hle⟩ ⟨h.le, h'.le⟩ h
    have c1 := bm ⟨h.le, h'.le⟩ ⟨hle, le_rfl⟩ h'
    beta_reduce at c0 c1
    rw [b0] at c0; rw [b1] at c1
    have hcd : ∀ t ∈ Set.Ico a (sR n k lam a), ℓ.cdf t = lam / RMUA.h n k (pR n k lam a) := fun t ht => by
      rw [l2 t ⟨ht.1, ht.2.le.trans hs1.le⟩]; unfold Kcdf; rw [if_pos ht.2]
    refine ⟨lam / RMUA.h n k (pR n k lam a), ⟨c0, c1⟩, sR n k lam a, ⟨has, hs1⟩, pR n k lam a, hp, ?_, fun t ht => ?_, ?_, rfl⟩
    · rw [← hcd a ⟨le_rfl, has⟩]
      unfold Lottery.cdf
      rw [l1, add_zero, measureReal_def, measureReal_def]
      congr 1
      refine measure_eq_measure_of_null_diff (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) ?_
      have hsup := ℓ.supp
      rw [l1, add_zero] at hsup
      refine measure_mono_null (fun z hz => ?_) hsup
      have hz1 : z ≤ a := hz.1
      have hz2 : z ≠ a := hz.2
      exact fun hc => hz2 (le_antisymm hz1 hc.1)
    · rcases ht.2.eq_or_lt with e | e
      · rw [e, l2 _ ⟨has.le, hs1.le⟩, H.K_at_s]
      · exact hcd t ⟨ht.1, e⟩
    · exact H.K_continuousOn.congr fun t ht => l2 t ⟨has.le.trans ht.1, ht.2⟩
  · -- the high regime
    refine ⟨?_, ?_, ?_⟩
    · refine reserve_ext (ℓ := ℓ) (ℓ' := fixedLottery a ⟨le_rfl, h1.le⟩) l1 rfl fun t ht => ?_
      have hh : lam / RMUA.h n k (pZero n k lam) = 1 := by
        rw [← pR_aZero (n := n) (k := k) (lam := lam) hk hkn hlam]
        exact (random_reserve_statics (n := n) (k := k) (lam := lam) hk hkn hlam).2.2.2.2.2.1
      have e1 : ℓ.cdf t = 1 := by
        rw [l2 t ht]
        rcases ht.2.eq_or_lt with e | e
        · rw [e, H.K_at_one]
        · unfold Kcdf; rw [sR_high hk hkn hlam h, if_pos e, pR_high hk hkn hlam h1 h, hh]
      rw [e1]
      unfold Lottery.cdf fixedLottery
      simp [measureReal_def, Measure.dirac_apply' a measurableSet_Iic, ht.1]
    · unfold FR; rw [pR_high hk hkn hlam h1 h, sR_high hk hkn hlam h]
    · rw [hv, VR_high hk hkn hlam h0 h1 h]

/-- **Theorem 5 as printed.** There is a cutoff `a_s∈[a₀,1)`, namely `π₀/g_{k-1}(π₀)`, such that an auction without a reserve is optimal among
standard mechanisms if and only if `a≥a_s`. If `k=1`, then `a_s=a₀` and `V_S=V_R` for every `a`. If `k>1`, then `a_s>a₀`, and the three cases of the
display hold. -/
theorem theorem5_printed (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    ∃ aS ∈ Set.Ico (aZero n k lam) 1, aS = pZero n k lam / gj n k (k - 1) (pZero n k lam) ∧
      (∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a < 1),
        IsOptimal lam (standard n k a 1) (vick n k h0 h1.le hkn.le a ⟨le_rfl, h1.le⟩).toMechanism ↔ aS ≤ a) ∧
      (k = 1 → aS = aZero n k lam ∧ ∀ a : ℝ, 0 ≤ a → a < 1 → value lam (standard n k a 1) = value lam (randReserve n k a 1)) ∧
      (1 < k → aZero n k lam < aS ∧ ∀ a : ℝ, 0 ≤ a → a < 1 →
        let V := value lam (univ : Set (Mechanism n k a 1))
        let VS := value lam (standard n k a 1)
        let VR := value lam (randReserve n k a 1)
        (a ≤ aLow n k lam → V = VS ∧ VS = VR) ∧
        (aLow n k lam < a → a < aS → V < VS ∧ VS < VR) ∧
        (aS ≤ a → V < VS ∧ VS = VR ∧ VR = ((Va n k lam a : ℝ) : EReal))) := by
  obtain ⟨o1, o2, o3⟩ := aS_order (n := n) hk hkn hlam
  refine ⟨aS n k lam, ⟨o1, o2⟩, rfl, fun a h0 h1 => (theorem5 hk hkn hlam h0 h1).2.2, fun h => ⟨(o3.2 h).symm, fun a h0 h1 =>
    (theorem5 hk hkn hlam h0 h1).1 h⟩, fun h => ⟨lt_of_le_of_ne o1 fun e => ?_, fun a h0 h1 => (theorem5 hk hkn hlam h0 h1).2.1 h⟩⟩
  have := o3.1 e; omega

/-- **The two formats at `F⋆` (after Theorem 1).** At every threshold above the lowest value of `F⋆`, the Vickrey auction earns more than the pooling
auction if `a<a̲`, the two earn the same if `a̲≤a≤a̅`, and the pooling auction earns more if `a>a̅`. By `expected_revenue`, `RV` and `RP` are the expected
revenues of the two formats. -/
theorem formats_at_Fstar (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) {a s : ℝ} (h0 : 0 ≤ a) (h1 : a < 1)
    (hs : s ∈ Set.Ioc (uOpt n k lam a) 1) :
    (a < aLow n k lam → RP n k a 1 (Fstar n k lam a) s < RV n k 1 (Fstar n k lam a) s) ∧
    (a ∈ Set.Icc (aLow n k lam) (aHigh n k lam) → RP n k a 1 (Fstar n k lam a) s = RV n k 1 (Fstar n k lam a) s) ∧
    (aHigh n k lam < a → RV n k 1 (Fstar n k lam a) s < RP n k a 1 (Fstar n k lam a) s) := by
  have H := thrHyp_opt (a := a) hk hkn hlam h1
  have hu : uOpt n k lam a = erU (xOpt n k lam a) (cOpt n k lam a) :=
    (erU_table (a := a) hk hkn hlam).symm
  have hcu := c_lt_erU H.hx H.hc
  have hus : erU (xOpt n k lam a) (cOpt n k lam a) < s := hu ▸ hs.1
  have hsc : 0 < s - cOpt n k lam a := by linarith
  have hw : wtail (Fstar n k lam a) s = (1 - cOpt n k lam a) * xOpt n k lam a / (s - cOpt n k lam a) :=
    wtail_erLaw H.hx H.hx1.le H.hc ⟨hus.le, hs.2⟩
  have hq : wtail (Fstar n k lam a) s < 1 := by
    rw [hw, div_lt_one hsc]; unfold erU at hus; linarith
  obtain ⟨t1, t2⟩ : (RV n k 1 (Fstar n k lam a) s < RP n k a 1 (Fstar n k lam a) s ↔ s * wtail (Fstar n k lam a) s < a) ∧
      (RP n k a 1 (Fstar n k lam a) s < RV n k 1 (Fstar n k lam a) s ↔ a < s * wtail (Fstar n k lam a) s) := (tradeoff_sign h0 ⟨H.ha.trans hus.le, hs.2⟩ hk hkn.le H.isLaw).1 hq
  have hr := aLow_lt_aHigh (n := n) hk hkn hlam
  have hs0 : 0 < s := (aLow_spec hk hkn hlam).1.1.trans_le (by
    rcases le_or_gt a (aLow n k lam) with h | h
    · rw [← (table_low (a := a) hk hkn hlam h).2.1]; exact hs.1.le
    · exact h.le.trans (H.ha.trans hus.le))
  have low : a ≤ aLow n k lam → s * wtail (Fstar n k lam a) s = aLow n k lam := fun h => by
    obtain ⟨e1, -, e3⟩ := table_low (a := a) hk hkn hlam h
    rw [hw, e1, e3, sub_zero, sub_zero, one_mul, mul_div_cancel₀ _ hs0.ne']
  refine ⟨fun h => t2.2 (by rw [low h.le]; exact h), fun h => ?_, fun h => t1.2 ?_⟩
  · have e : s * wtail (Fstar n k lam a) s = a := by
      rcases h.1.eq_or_lt with h2 | h2
      · rw [low h2.ge]; exact h2
      rcases h.2.eq_or_lt with h3 | h3
      · obtain ⟨e1, -, e3⟩ := table_high (a := a) (n := n) (k := k) (lam := lam) hk hkn hlam h3.ge
        rw [hw, e1, e3, h3, sub_self, zero_div, sub_zero, sub_zero, one_mul, mul_div_cancel₀ _ hs0.ne']
      · obtain ⟨e1, -, e3⟩ := table_mid (a := a) (n := n) (k := k) (lam := lam) h2 h3
        rw [hw, e1, e3, sub_zero, sub_zero, one_mul, mul_div_cancel₀ _ hs0.ne']
    exact le_antisymm (not_lt.1 fun h3 => (e ▸ t1.1 h3).false) (not_lt.1 fun h3 => (e ▸ t2.1 h3).false)
  · obtain ⟨e1, -, e3⟩ := table_high (a := a) (n := n) (k := k) (lam := lam) hk hkn hlam h.le
    have hρ := (aHigh_spec hk hkn hlam).1
    have h1ρ : 0 < 1 - aHigh n k lam := sub_pos.2 hρ.2
    have hc : 0 < cOpt n k lam a := by rw [e3]; exact div_pos (sub_pos.2 h) h1ρ
    have hac : (1 - cOpt n k lam a) * xOpt n k lam a = a - cOpt n k lam a := by
      rw [e1, e3]; field_simp; ring
    have has : a < s := H.ha.trans_lt hus
    rw [hw, hac, mul_div_assoc', div_lt_iff₀ hsc]
    nlinarith

/-! ### Numbers in Section 6 -/

private theorem h12 : 1 ≤ 2 := by norm_num
private theorem h23 : 2 < 3 := by norm_num

/-- Two units and three buyers at `a=0.3`; these two numbers were in an earlier version of Section 6.1. Under the worst case of the best common reserve, a buyer wins without a reserve with
probability `g₀(π)≃0.93` if no rival is high and `g₁(π)≃0.89` if one is. -/
theorem section6_wins : |gj 3 2 0 (pR 3 2 1 (3 / 10)) - 0.93| < 0.005 ∧ |gj 3 2 1 (pR 3 2 1 (3 / 10)) - 0.89| < 0.005 := by
  obtain ⟨h1, h2⟩ := pR32
  constructor
  · unfold gj; rw [abs_lt]; constructor <;> norm_num <;> linarith
  · rw [gj32, abs_lt]; constructor <;> norm_num <;> linarith

/-- **Section 6.1 and Appendix E.3.** In the same setting, the bound (D-2) at `(π,r)=(0.804,0.337)` gives `V_S≥0.682`. -/
theorem section6_lower : (0.682 : ℝ) < stdLower 3 2 1 (3 / 10) 0.804 0.337 ∧
    ((0.682 : ℝ) : EReal) < value 1 (standard 3 2 (3 / 10) 1) := by
  have key : (0.682 : ℝ) < stdLower 3 2 1 (3 / 10) 0.804 0.337 := by
    obtain ⟨a1, -⟩ := RatEval.ln_bounds 1 12 (x := 0.804 * 0.337) (by norm_num) (by norm_num)
    obtain ⟨-, b2⟩ := RatEval.ln_bounds 0 12 (x := 0.804) (by norm_num) (by norm_num)
    have c1 : (1.3058 : ℚ) < RatEval.lnLo 1 12 (0.804 * 0.337) := by decide +kernel
    have c2 : RatEval.lnHi 0 12 0.804 < 0.21816 := by decide +kernel
    have d1 := ((Rat.cast_lt (K := ℝ)).2 c1).trans_le a1
    have d2 := b2.trans_lt ((Rat.cast_lt (K := ℝ)).2 c2)
    push_cast at d1 d2
    have s : Finset.range 2 = {0, 1} := rfl
    unfold stdLower
    rw [Wd32 (by norm_num) (by norm_num) (by norm_num) (by norm_num), A32, s, Finset.sum_pair (by norm_num), gj32]
    unfold gj binP
    norm_num at d1 d2 ⊢
    linarith
  refine ⟨key, lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 key) (le_iInf₂ fun M hM => ?_)⟩
  exact lemma4 h12 h23.le zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM

end RMUA
