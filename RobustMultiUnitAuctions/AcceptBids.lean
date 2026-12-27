import RobustMultiUnitAuctions.TextClaims

/-!
# Lemma 4 in words (Section 6.3 and Appendix D.3)

Let `J` be a set of numbers below `k`. In `acceptAuction J`, a buyer who faces `j` rivals with bids of at least `s` faces no reserve if `j∈J` and the
reserve `s` otherwise, and ties are broken at random. Thus the seller accepts low bids for `j∈J` and rejects them for all other `j`. Lemma 4 says that the smallest
loss of these auctions at `F_{p,s}` is a lower bound on the worst-case loss of every standard mechanism.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a lam p s : ℝ} {J : Finset ℕ}

open scoped Classical in
/-- The rule that accepts low bids exactly when the number of rivals with bids of at least `s` is in `J`. -/
def acceptWins (k : ℕ) (a s : ℝ) (J : Finset ℕ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  if cntOn (Finset.univ.erase i) (Ici s) v ∈ J then vickWins k a π v i else vickWins k s π v i

theorem vickWins_anti (has : a ≤ s) {π : Equiv.Perm (Fin n)} {v : Fin n → ℝ} {i : Fin n} (h : vickWins k s π v i) : vickWins k a π v i := by
  classical
  refine ⟨has.trans h.1, lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_) h.2⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  refine ⟨?_, hj.2⟩
  rcases hj.2 with h1 | h1
  · exact h.1.trans h1.le
  · exact h.1.trans h1.1.ge

theorem acceptWins_vick (has : a ≤ s) {π : Equiv.Perm (Fin n)} {v : Fin n → ℝ} {i : Fin n} (h : acceptWins k a s J π v i) : vickWins k a π v i := by
  unfold acceptWins at h; split_ifs at h
  · exact h
  · exact vickWins_anti has h

theorem acceptWins_cap (has : a ≤ s) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    {i | acceptWins k a s J π v i}.ncard ≤ k := by
  refine (Set.ncard_le_ncard (t := {i | vickWins k a π v i}) (fun i hi => acceptWins_vick has hi) (Set.toFinite _)).trans ?_
  rw [ncard_vickWins]; exact min_le_right _ _

theorem monoRule_accept (π : Equiv.Perm (Fin n)) : MonoRule a 1 (acceptWins k a s J π) := by
  intro v i r hr z hz hrz hw
  unfold acceptWins at hw ⊢
  rw [cntOn_erase_update] at hw ⊢
  split_ifs at hw ⊢
  · exact monoRule_vick π v i r hr z hz hrz hw
  · exact monoRule_vick π v i r hr z hz hrz hw

theorem measurableSet_vick_perm (t : ℝ) (i : Fin n) :
    MeasurableSet {z : Equiv.Perm (Fin n) × (Fin n → ℝ) | vickWins k t z.1 z.2 i} := by
  have hm : Measurable fun z : Equiv.Perm (Fin n) × (Fin n → ℝ) =>
      ((((false, t), z.1), z.2) : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ)) := by fun_prop
  exact hm (measurableSet_vickWins i)

theorem measurableSet_accept (i : Fin n) :
    MeasurableSet {z : Equiv.Perm (Fin n) × (Fin n → ℝ) | acceptWins k a s J z.1 z.2 i} := by
  have h2 : MeasurableSet {z : Equiv.Perm (Fin n) × (Fin n → ℝ) | cntOn (Finset.univ.erase i) (Ici s) z.2 ∈ J} :=
    ((measurable_cntOn _ measurableSet_Ici).comp measurable_snd) (J.measurableSet)
  have : {z : Equiv.Perm (Fin n) × (Fin n → ℝ) | acceptWins k a s J z.1 z.2 i} =
      ({z | cntOn (Finset.univ.erase i) (Ici s) z.2 ∈ J} ∩ {z | vickWins k a z.1 z.2 i}) ∪
      ({z | cntOn (Finset.univ.erase i) (Ici s) z.2 ∈ J}ᶜ ∩ {z | vickWins k s z.1 z.2 i}) := by
    ext z
    simp only [acceptWins, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    split_ifs with h <;> simp [h]
  rw [this]
  exact (h2.inter (measurableSet_vick_perm a i)).union (h2.compl.inter (measurableSet_vick_perm s i))

/-- **The auction in Lemma 4.** Ties are broken at random. -/
noncomputable def acceptAuction (ha0 : 0 ≤ a) (has : a ≤ s) (hs1 : s ≤ 1) (J : Finset ℕ) : CoinMechanism n k a 1 :=
  critMech ha0 (has.trans hs1) (permLaw n) (acceptWins k a s J) measurableSet_accept
    (fun π v _ => acceptWins_cap has π v) monoRule_accept

theorem acceptAuction_truthful (ha0 : 0 ≤ a) (has : a ≤ s) (hs1 : s ≤ 1) :
    (acceptAuction ha0 has hs1 J : CoinMechanism n k a 1).ExPostTruthful := critMech_exPostTruthful _ _ _ _ _ _ _

theorem acceptAuction_standard (ha0 : 0 ≤ a) (has : a ≤ s) (hs1 : s ≤ 1) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (acceptAuction (k := k) ha0 has hs1 J).toMechanism ∈ standard n k a 1 := by
  intro v _ i hi
  change (permLaw n).real {π | acceptWins k a s J π v i} = 0
  have : {π : Equiv.Perm (Fin n) | acceptWins k a s J π v i} = ∅ := by
    ext π
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => vickWins_not_low hk hkn hi _ _ (acceptWins_vick has h)
  rw [this]; simp

open scoped Classical in
theorem critPay_accept (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    critPay a 1 (acceptWins k a s J π) v i = critPay a 1 (vickWins k s π) v i +
      ∑ j ∈ J, ((if cntOn (Finset.univ.erase i) (Ici s) v = j then critPay a 1 (vickWins k a π) v i else 0) -
        if cntOn (Finset.univ.erase i) (Ici s) v = j then critPay a 1 (vickWins k s π) v i else 0) := by
  have h1 : critPay a 1 (acceptWins k a s J π) v i =
      if cntOn (Finset.univ.erase i) (Ici s) v ∈ J then critPay a 1 (vickWins k a π) v i else critPay a 1 (vickWins k s π) v i := by
    unfold critPay acceptWins
    simp only [cntOn_erase_update]
    split_ifs <;> rfl
  rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  split_ifs <;> ring

theorem gap_ae (ha0 : 0 ≤ a) (ha : a < s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ t ∂(gapLaw a p s), t ∈ Ioi a ↔ t ∈ Ici s := by
  have hs0 : 0 < s := ha0.trans_lt ha
  haveI := (isLaw_gap ha.le hs0 hs1 hp0 hp1).prob
  have h1 : (gapLaw a p s).real (Ioi a) = p := tail_gap_low ha.le hs0 hs1 hp0 hp1 le_rfl ha
  have h2 : (gapLaw a p s).real (Ici s) = p := wtail_gap_low ha.le hs0 hs1 hp0 hp1 ha le_rfl
  have h3 : Ici s ⊆ Ioi a := fun t ht => ha.trans_le ht
  have h4 : (gapLaw a p s).real (Ioi a \ Ici s) = 0 := by
    rw [measureReal_diff h3 measurableSet_Ici, h1, h2, sub_self]
  rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem] at h4
  filter_upwards [h4] with t ht
  exact ⟨fun h => by_contra fun h' => ht ⟨h, h'⟩, fun h => h3 h⟩

theorem gap_cnt_ae (ha0 : 0 ≤ a) (ha : a < s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) (i : Fin n) :
    ∀ᵐ v ∂(iid n (gapLaw a p s)), cntOn (Finset.univ.erase i) (Ioi a) v = cntOn (Finset.univ.erase i) (Ici s) v := by
  classical
  haveI := (isLaw_gap ha.le (ha0.trans_lt ha) hs1 hp0 hp1).prob
  have h : ∀ j : Fin n, ∀ᵐ v ∂(iid n (gapLaw a p s)), v j ∈ Ioi a ↔ v j ∈ Ici s := fun j =>
    (measurePreserving_eval (fun _ : Fin n => gapLaw a p s) j).quasiMeasurePreserving.ae (gap_ae ha0 ha hs1 hp0 hp1)
  filter_upwards [ae_all_iff.2 h] with v hv
  unfold cntOn
  exact congrArg _ (Finset.filter_congr fun j _ => hv j)

/-- Expected revenue at `F_{p,s}`: accepting low bids for `j` changes a buyer's payment from `ps` to `a g_j(p)`. -/
theorem revenue_accept (ha0 : 0 ≤ a) (ha : a < s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) (hkn : k ≤ n) (hJ : J ⊆ range k) :
    ∫ v, ∑ i, (acceptAuction (k := k) ha0 ha.le hs1 J).toMechanism.p v i ∂(iid n (gapLaw a p s)) =
      A n k (p * s) + n * ∑ j ∈ J, binP (n - 1) j p * (a * gj n k j p - p * s) ∧
    Integrable (fun v => ∑ i, (acceptAuction (k := k) ha0 ha.le hs1 J).toMechanism.p v i) (iid n (gapLaw a p s)) := by
  classical
  have hs0 : 0 < s := ha0.trans_lt ha
  have ha1 : a ≤ 1 := ha.le.trans hs1
  have hF := isLaw_gap ha.le hs0 hs1 hp0 hp1
  haveI := hF.prob
  set F := gapLaw a p s
  have hp : ∀ v i, (acceptAuction (k := k) ha0 ha.le hs1 J).toMechanism.p v i =
      (∑ π : Equiv.Perm (Fin n), critPay a 1 (acceptWins k a s J π) v i) / n.factorial := fun v i => by
    rw [← integral_permLaw]; rfl
  have mV : ∀ (t : ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n), Measurable fun v : Fin n → ℝ => critPay a 1 (vickWins k t π) v i := fun t π i =>
    (measurable_critPay ha1 (measurableSet_vick_perm t) (fun π => monoRule_vick π) i).comp (measurable_const.prodMk measurable_id)
  have iV : ∀ (t : ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n), Integrable (fun v => critPay a 1 (vickWins k t π) v i) (iid n F) := fun t π i => by
    refine Integrable.of_bound (C := 1) (mV t π i).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have := critPay_mem (W := vickWins k t π) ha0 ha1 v i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  have iC : ∀ (t : ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) (j : ℕ), Integrable (fun v =>
      if cntOn (Finset.univ.erase i) (Ici s) v = j then critPay a 1 (vickWins k t π) v i else 0) (iid n F) := fun t π i j => by
    have : (fun v => if cntOn (Finset.univ.erase i) (Ici s) v = j then critPay a 1 (vickWins k t π) v i else 0) =
        {v : Fin n → ℝ | cntOn (Finset.univ.erase i) (Ici s) v = j}.indicator fun v => critPay a 1 (vickWins k t π) v i := by
      ext v; simp [Set.indicator]
    rw [this]
    exact (iV t π i).indicator ((measurable_cntOn _ measurableSet_Ici) (measurableSet_singleton j))
  have iA : ∀ (π : Equiv.Perm (Fin n)) (i : Fin n), Integrable (fun v => critPay a 1 (acceptWins k a s J π) v i) (iid n F) := fun π i => by
    simp_rw [critPay_accept]
    exact (iV s π i).add (integrable_finset_sum _ fun j _ => (iC a π i j).sub (iC s π i j))
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  -- the change for one buyer, averaged over priority orders
  have hj : ∀ (i : Fin n), ∀ j ∈ J, (∑ π : Equiv.Perm (Fin n), ∫ v, (if cntOn (Finset.univ.erase i) (Ici s) v = j then
      critPay a 1 (vickWins k a π) v i else 0) ∂(iid n F)) = n.factorial * (binP (n - 1) j p * (a * gj n k j p)) := fun i j hj => by
    rw [← floor_payment_cond ha0 ha hs1 hp0 hp1 hkn i (Finset.mem_range.1 (hJ hj)), ← integral_const_mul, ← integral_finset_sum _ fun π _ => iC a π i j]
    refine integral_congr_ae ?_
    filter_upwards [gap_cnt_ae (n := n) ha0 ha hs1 hp0 hp1 i] with v hv
    rw [hv]
    split_ifs
    · field_simp
    · simp
  have hs' : ∀ π : Equiv.Perm (Fin n), ∑ i, ∫ v, critPay a 1 (vickWins k s π) v i ∂(iid n F) = A n k (p * s) := fun π => by
    rw [← integral_finset_sum _ fun i _ => iV s π i, integral_vick hF ha0 ⟨ha.le, hs1⟩ hkn π,
      RV_gap_high ha.le hs0 hs1 hp0 hp1 ha le_rfl hs1]
  have hone : ∀ i : Fin n, ∑ π : Equiv.Perm (Fin n), ∫ v, critPay a 1 (acceptWins k a s J π) v i ∂(iid n F) =
      (∑ π : Equiv.Perm (Fin n), ∫ v, critPay a 1 (vickWins k s π) v i ∂(iid n F)) +
        n.factorial * ∑ j ∈ J, binP (n - 1) j p * (a * gj n k j p - p * s) := fun i => by
    have h1 : ∀ π : Equiv.Perm (Fin n), ∫ v, critPay a 1 (acceptWins k a s J π) v i ∂(iid n F) =
        ∫ v, critPay a 1 (vickWins k s π) v i ∂(iid n F) + ∑ j ∈ J, ((∫ v, (if cntOn (Finset.univ.erase i) (Ici s) v = j then
          critPay a 1 (vickWins k a π) v i else 0) ∂(iid n F)) - binP (n - 1) j p * (p * s)) := fun π => by
      simp_rw [critPay_accept]
      have i3 : ∀ j ∈ J, Integrable (fun v => (if cntOn (Finset.univ.erase i) (Ici s) v = j then critPay a 1 (vickWins k a π) v i else 0) -
          if cntOn (Finset.univ.erase i) (Ici s) v = j then critPay a 1 (vickWins k s π) v i else 0) (iid n F) :=
        fun j _ => (iC a π i j).sub (iC s π i j)
      rw [integral_add (iV s π i) (integrable_finset_sum _ i3), integral_finset_sum _ i3]
      congr 1
      refine Finset.sum_congr rfl fun j hjJ => ?_
      rw [integral_sub (iC a π i j) (iC s π i j), reserve_payment_cond ha0 ha hs1 hp0 hp1 hkn π i (Finset.mem_range.1 (hJ hjJ))]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hjJ => ?_
    rw [Finset.sum_sub_distrib, hj i j hjJ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hp]
  have i2 : ∀ i : Fin n, Integrable (fun v => (∑ π : Equiv.Perm (Fin n), critPay a 1 (acceptWins k a s J π) v i) / n.factorial) (iid n F) :=
    fun i => (integrable_finset_sum _ fun π _ => iA π i).div_const _
  refine ⟨?_, integrable_finset_sum _ fun i _ => i2 i⟩
  rw [integral_finset_sum _ fun i _ => i2 i]
  have h2 : ∀ i : Fin n, ∫ v, (∑ π : Equiv.Perm (Fin n), critPay a 1 (acceptWins k a s J π) v i) / n.factorial ∂(iid n F) =
      (∑ π : Equiv.Perm (Fin n), ∫ v, critPay a 1 (vickWins k s π) v i ∂(iid n F)) / n.factorial +
        ∑ j ∈ J, binP (n - 1) j p * (a * gj n k j p - p * s) := fun i => by
    rw [integral_div, integral_finset_sum _ fun π _ => iA π i, hone i, add_div, mul_div_cancel_left₀ _ hfac]
  simp_rw [h2]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl fun π _ => hs' π, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel_left₀ _ hfac]

/-- The loss of `acceptAuction J` at `F_{p,s}`. -/
theorem loss_accept (ha0 : 0 ≤ a) (ha : a < s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) (hn : 1 ≤ n) (hkn : k ≤ n) (hJ : J ⊆ range k) :
    loss lam (acceptAuction (n := n) (k := k) ha0 ha.le hs1 J).toMechanism (gapLaw a p s) =
      ((lam * Wd n k a (p * s) p - A n k (p * s) - n * ∑ j ∈ J, binP (n - 1) j p * (a * gj n k j p - p * s) : ℝ) : EReal) := by
  obtain ⟨h1, h2⟩ := revenue_accept ha0 ha hs1 hp0 hp1 hkn hJ
  unfold loss Rev
  rw [eexp_of_integrable h2, h1, Bench_gap ha.le (ha0.trans_lt ha) hs1 hp0 hp1 hkn hn, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

/-- **Lemma 4 as printed.** Let `k≤n`, `0<π<1` and `a<r≤1`. For each set `J` of numbers below `k`, `acceptAuction J` is a truthful standard
auction that breaks ties at random and accepts low bids exactly when the number of high rivals is in `J`. The smallest loss of these auctions at `F_{π,r}`
equals the right side of (D-2), and the worst-case loss of every standard mechanism is at least this large. -/
theorem lemma4_printed (hk : 1 ≤ k) (hkn : k ≤ n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha : a < s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    let M := fun J : Finset ℕ => acceptAuction (n := n) (k := k) ha0 ha.le hs1 J
    (∀ J ⊆ range k, (M J).ExPostTruthful ∧ (M J).toMechanism ∈ standard n k a 1) ∧
    (∃ J₀ ⊆ range k, loss lam (M J₀).toMechanism (gapLaw a p s) = ((stdLower n k lam a p s : ℝ) : EReal) ∧
      (∀ J ⊆ range k, loss lam (M J₀).toMechanism (gapLaw a p s) ≤ loss lam (M J).toMechanism (gapLaw a p s)) ∧
      ∀ M' ∈ standard n k a 1, loss lam (M J₀).toMechanism (gapLaw a p s) ≤ worstLoss lam M') := by
  classical
  intro M
  refine ⟨fun J _ => ⟨acceptAuction_truthful _ _ _, acceptAuction_standard _ _ _ hk hkn⟩,
    (range k).filter (fun j => 0 ≤ a * gj n k j p - p * s), Finset.filter_subset _ _, ?_⟩
  have e : loss lam (M ((range k).filter (fun j => 0 ≤ a * gj n k j p - p * s))).toMechanism (gapLaw a p s) =
      ((stdLower n k lam a p s : ℝ) : EReal) := by
    rw [loss_accept ha0 ha hs1 hp0 hp1.le (hk.trans hkn) hkn (Finset.filter_subset _ _), EReal.coe_eq_coe_iff, stdLower, Finset.sum_filter]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [max_eq_left h]
    · rw [max_eq_right (not_le.1 h).le, mul_zero]
  refine ⟨e, fun J hJ => ?_, fun M' hM' => e.trans_le (lemma4 hk hkn hlam.le ha0 hp0 hp1.le ha hs1 hM')⟩
  rw [e, loss_accept ha0 ha hs1 hp0 hp1.le (hk.trans hkn) hkn hJ, EReal.coe_le_coe_iff, stdLower]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) _
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ 0) (binP_nonneg hp0.le hp1.le)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hJ fun j _ _ => mul_nonneg (binP_nonneg hp0.le hp1.le) (le_max_right _ _)

/-- **The text after Lemma 4.** The bound equals `V_R` if `a≥a_s`, at `π=π₀` and `r=1`, and also if `k=1` and `a̲<a<a₀`, at the `π` and `r` of
Theorem 4. -/
theorem lemma4_bound_eq (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (aS n k lam ≤ a → ((stdLower n k lam a (pZero n k lam) 1 : ℝ) : EReal) = value lam (randReserve n k a 1)) ∧
    (k = 1 → aLow n k lam < a → a < aZero n k lam →
      ((stdLower n k lam a (pR n k lam a) (sR n k lam a) : ℝ) : EReal) = value lam (randReserve n k a 1)) := by
  have hv := (theorem4 (n := n) hk hkn hlam ha0 ha1).2.2
  constructor
  · intro ha
    have hp0 := pZero_spec hk hkn hlam
    have ha' := (aS_order hk hkn hlam).1.trans ha
    rw [hv, EReal.coe_eq_coe_iff, stdLower_eq hk hkn.le hp0.1.1.le hp0.1.2, VR_eq hk hkn hlam ha0 ha1,
      pR_high hk hkn hlam ha1 ha', sR_high hk hkn hlam ha']
    intro j hj
    rw [mul_one]
    refine ((aS_le_iff hk hkn hlam).1 ha).trans (mul_le_mul_of_nonneg_left ?_ ha0)
    rcases eq_or_lt_of_le (by omega : j ≤ k - 1) with h | h
    · rw [h]
    · exact (gj_strictAnti hkn hp0.1.2 h (by omega)).le
  · intro hk1 h h2
    have hm : a ∈ Set.Ioo (aLow n k lam) (aZero n k lam) := ⟨h, h2⟩
    have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
    obtain ⟨h1, -⟩ := pR_mid hk hkn hlam hm
    have hp : 0 < pR n k lam a := H.hp0
    have hy : pR n k lam a * sR n k lam a = a * gg n k (pR n k lam a) := by rw [sR_mid hm, mul_div_cancel₀ _ hp.ne']
    rw [hv, EReal.coe_eq_coe_iff, stdLower_eq hk hkn.le hp.le h1.2, VR_eq hk hkn hlam ha0 ha1]
    intro j hj
    have hj0 : j = k - 1 := by omega
    rw [hy, hj0, (gj_last_le_gg hk hkn hp h1.2).2.2 hk1]

end RMUA
