import RobustMultiUnitAuctions.Supplements
import RobustMultiUnitAuctions.OrderOfPlay
import RobustMultiUnitAuctions.Scaling

/-!
# Remaining claims in the prose

* Section 2: Theorem 1 on `[a,b]` in the original units.
* Appendix A.2: implementation by one uniform draw `U` with threshold `G⁻¹(U)`.
* Section 4.4: `∂V/∂a` at `a=0`.
* Section 5.2: the conditional expected payments behind (13), and the exact condition `a≥a₀` (Appendix C.2) under which the floor is a
  best reserve against `F_{π₀,1}`.
* Section 5.2 (dash-dotted curves of Figure 2): both saddle distributions are flat on the same interval.
* From an earlier version of the paper: rounding prices down for `k=n`.
* Appendix D.4: the maximizer of `Φ` is unique and solves `Θ(z)=Θ(z/a)`.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b x c lam p s : ℝ}

/-! ### Conditional payments behind (13) -/

/-- Payment to `Vick(a)` by buyer `i`, averaged over priorities, when `j<k` rivals bid above the floor `a`: a high bidder pays
`a`, and a bidder at the floor pays `a` with the probability `(k-j)/(n-j)` of winning the lottery among tied bids. -/
theorem floor_payment_avg (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hkn : k ≤ n) {v : Fin n → ℝ} (hv : v ∈ box n a 1) (i : Fin n)
    {j : ℕ} (hj : j < k) (hc : cntOn (Finset.univ.erase i) (Ioi a) v = j) :
    (∑ π : Equiv.Perm (Fin n), critPay a 1 (vickWins k a π) v i) / n.factorial =
      a * (if a < v i then 1 else ((k : ℝ) - j) / (n - j)) := by
  classical
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hcnt : cnt (Ioi a) v ≤ k := by
    rw [cntOn_erase (Ioi a) v i, hc]; split_ifs <;> omega
  have hord : ordStat v (k + 1) ≤ a := by
    rcases hkn.eq_or_lt with e | hkn
    · unfold ordStat; rw [dif_neg (by omega)]; exact ha0
    by_contra h
    have := (lt_ordStat_iff v (by omega) (by omega : k + 1 ≤ n) a).1 (not_le.1 h)
    omega
  have hpay : ∀ π, critPay a 1 (vickWins k a π) v i = if vickWins k a π v i then a else 0 := fun π => by
    unfold critPay
    split_ifs with h
    · rw [vick_critPrice ha0 ⟨le_rfl, ha1⟩ hkn π hv h, max_eq_left hord]
    · rfl
  simp_rw [hpay]
  by_cases hi : a < v i
  · have hw : ∀ π, vickWins k a π v i := fun π => by
      refine ⟨hi.le, lt_of_le_of_lt ?_ hj⟩
      rw [← hc]
      unfold cntOn
      refine Finset.card_le_card fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, Set.mem_Ioi] at hl ⊢
      refine ⟨fun h => beats_irrefl v π i (h ▸ hl.2), ?_⟩
      rcases hl.2 with h | h
      · exact hi.trans h
      · rw [h.1]; exact hi
    rw [if_pos hi]
    simp only [hw, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have hid : v i = a := le_antisymm (not_lt.1 hi) (hv i).1
    set T : Finset (Fin n) := {l | l ≠ i ∧ v l = a}
    set U : Finset (Fin n) := {l ∈ Finset.univ.erase i | v l ∈ Ioi a}
    have hUc : #U = j := by rw [← hc]; unfold cntOn; congr
    have hTc : #T + j + 1 = n := by
      have h1 : Finset.univ.erase i = T ∪ U := by
        ext l
        simp only [T, U, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and, Set.mem_Ioi]
        have := (hv l).1
        constructor
        · intro h
          rcases this.eq_or_lt with h2 | h2
          · exact Or.inl ⟨h, h2.symm⟩
          · exact Or.inr ⟨h, h2⟩
        · rintro (h | h) <;> exact h.1
      have h2 : Disjoint T U := by
        rw [Finset.disjoint_left]
        intro l h3 h4
        simp only [T, U, Finset.mem_filter, Set.mem_Ioi] at h3 h4
        exact absurd h3.2.2 (ne_of_gt h4.2)
      have h3 := Finset.card_union_of_disjoint h2
      rw [← h1, hUc, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h3
      have := i.pos; omega
    have hw : ∀ π : Equiv.Perm (Fin n), vickWins k a π v i ↔ #{l ∈ T | π l < π i} < k - j := fun π => by
      have h1 : ({l | a ≤ v l ∧ beats v π l i} : Finset (Fin n)) = U ∪ {l ∈ T | π l < π i} := by
        ext l
        simp only [T, U, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and,
          Set.mem_Ioi, beats, hid]
        constructor
        · rintro ⟨-, h | h⟩
          · exact Or.inl ⟨fun e => by rw [e, hid] at h; exact lt_irrefl _ h, h⟩
          · exact Or.inr ⟨⟨fun e => by rw [e] at h; exact lt_irrefl _ h.2, h.1⟩, h.2⟩
        · rintro (h | h)
          · exact ⟨h.2.le, Or.inl h.2⟩
          · exact ⟨h.1.2.ge, Or.inr ⟨h.1.2, h.2⟩⟩
      have h2 : Disjoint U {l ∈ T | π l < π i} := by
        rw [Finset.disjoint_left]
        intro l h3 h4
        simp only [T, U, Finset.mem_filter, Set.mem_Ioi] at h3 h4
        exact absurd h4.1.2.2 (ne_of_gt h3.2)
      have h3 := Finset.card_union_of_disjoint h2
      rw [← h1, hUc] at h3
      unfold vickWins
      constructor
      · rintro ⟨-, h⟩
        have h' : #({l | a ≤ v l ∧ beats v π l i} : Finset (Fin n)) < k := by convert h
        omega
      · intro h
        refine ⟨hid.ge, ?_⟩
        have h' : #({l | a ≤ v l ∧ beats v π l i} : Finset (Fin n)) < k := by omega
        convert h'
    have hiT : i ∉ T := by simp [T]
    have h4 := sum_perm_rank T hiT (m := k - j) (by omega)
    have e : ∀ π : Equiv.Perm (Fin n), (if vickWins k a π v i then a else 0) =
        a * (if #{l ∈ T | π l < π i} < k - j then (1 : ℝ) else 0) := fun π => by
      by_cases h : vickWins k a π v i
      · rw [if_pos h, if_pos ((hw π).1 h), mul_one]
      · rw [if_neg h, if_neg fun h' => h ((hw π).2 h'), mul_zero]
    simp_rw [e]
    rw [← Finset.mul_sum, h4, if_neg hi, Nat.cast_sub hj.le]
    have e2 : (#T : ℝ) + 1 = n - j := by
      have : ((#T + j + 1 : ℕ) : ℝ) = n := by rw [hTc]
      push_cast at this; linarith
    rw [e2]; field_simp

/-- **The payments behind (13), no reserve.** Against `F_{p,s}`, the expected payment of a given buyer to `Vick(a)` on the event
that exactly `j<k` rivals draw from the high component is `a g_j(p)` times the probability `P_j(p)` of that event. -/
theorem floor_payment_cond (ha0 : 0 ≤ a) (ha : a < s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) (hkn : k ≤ n)
    (i : Fin n) {j : ℕ} (hj : j < k) :
    ∫ v, (if cntOn (Finset.univ.erase i) (Ioi a) v = j then
      (∑ π : Equiv.Perm (Fin n), critPay a 1 (vickWins k a π) v i) / n.factorial else 0) ∂(iid n (gapLaw a p s)) =
      binP (n - 1) j p * (a * gj n k j p) := by
  classical
  have hs0 : 0 < s := ha0.trans_lt ha
  have hF := isLaw_gap ha.le hs0 hs1 hp0 hp1
  haveI := hF.prob
  set F := gapLaw a p s
  set r : ℝ := ((k : ℝ) - j) / (n - j)
  have htail : F.real (Ioi a) = p := tail_gap_low ha.le hs0 hs1 hp0 hp1 le_rfl ha
  set f : (Fin n → ℝ) → ℝ := fun v => (if cntOn (Finset.univ.erase i) (Ioi a) v = j then (1 : ℝ) else 0) *
    (a * (if a < v i then 1 else r))
  have h1 : ∫ v, (if cntOn (Finset.univ.erase i) (Ioi a) v = j then
      (∑ π : Equiv.Perm (Fin n), critPay a 1 (vickWins k a π) v i) / n.factorial else 0) ∂(iid n F) = ∫ v, f v ∂(iid n F) := by
    refine integral_congr_ae (hF.ae_box.mono fun v hv => ?_)
    simp only [f]
    split_ifs with h h2 h2
    · rw [floor_payment_avg ha0 (ha.le.trans hs1) hkn hv i hj h, if_pos h2]; ring
    · rw [floor_payment_avg ha0 (ha.le.trans hs1) hkn hv i hj h, if_neg h2]; ring
    · ring
    · ring
  have hm : Measurable f := by
    refine Measurable.mul ?_ (measurable_const.mul ?_)
    · exact Measurable.ite ((measurable_cntOn _ measurableSet_Ioi) (measurableSet_singleton j)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i)) measurable_const measurable_const
  have hi : Integrable f (iid n F) := by
    refine Integrable.of_bound (C := |a| * (1 + |r|)) hm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    simp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have b1 : |if cntOn (Finset.univ.erase i) (Ioi a) v = j then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> simp
    have b2 : |if a < v i then (1 : ℝ) else r| ≤ 1 + |r| := by
      split_ifs
      · simp
      · linarith
    calc _ ≤ 1 * (|a| * |if a < v i then (1 : ℝ) else r|) := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
  rw [h1, integral_update F hi i]
  have h2 : ∫ t, (if a < t then (1 : ℝ) else r) ∂F = p + (1 - p) * r := by
    have e : ∀ t : ℝ, (if a < t then (1 : ℝ) else r) = r + (Ioi a).indicator (fun _ => 1 - r) t := fun t => by
      by_cases h : a < t
      · rw [if_pos h, Set.indicator_of_mem (show t ∈ Ioi a from h)]; ring
      · rw [if_neg h, Set.indicator_of_notMem (show t ∉ Ioi a from h)]; ring
    simp_rw [e]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ioi), integral_const,
      integral_indicator_const _ measurableSet_Ioi, htail]
    simp; ring
  have h3 : ∀ v, ∫ t, f (Function.update v i t) ∂F =
      (if cntOn (Finset.univ.erase i) (Ioi a) v = j then (1 : ℝ) else 0) * (a * (p + (1 - p) * r)) := fun v => by
    simp only [f, cntOn_erase_update, Function.update_self]
    rw [integral_const_mul, integral_const_mul, h2]
  simp_rw [h3]
  rw [integral_mul_const, integral_cntOn F (Finset.univ.erase i) measurableSet_Ioi (fun m => if m = j then (1 : ℝ) else 0), htail,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h4 : binE (n - 1) (fun m => if m = j then (1 : ℝ) else 0) p = binP (n - 1) j p := by
    unfold binE
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [h4]; rfl

/-- **The payments behind (13), reserve `s`.** On the event that `j<k` rivals bid at least `s`, a given buyer pays `s` when she bids at
least `s`, whatever the priority order; so against `F_{p,s}` she pays `y=ps` in expectation. -/
theorem reserve_payment_cond (ha0 : 0 ≤ a) (ha : a < s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin n)) (i : Fin n) {j : ℕ} (hj : j < k) :
    ∫ v, (if cntOn (Finset.univ.erase i) (Ici s) v = j then critPay a 1 (vickWins k s π) v i else 0)
      ∂(iid n (gapLaw a p s)) = binP (n - 1) j p * (p * s) := by
  classical
  have hs0 : 0 < s := ha0.trans_lt ha
  have hF := isLaw_gap ha.le hs0 hs1 hp0 hp1
  haveI := hF.prob
  set F := gapLaw a p s
  have htail : F.real (Ici s) = p := wtail_gap_low ha.le hs0 hs1 hp0 hp1 ha le_rfl
  set f : (Fin n → ℝ) → ℝ := fun v => (if cntOn (Finset.univ.erase i) (Ici s) v = j then (1 : ℝ) else 0) *
    (if s ≤ v i then s else 0)
  have h1 : ∫ v, (if cntOn (Finset.univ.erase i) (Ici s) v = j then critPay a 1 (vickWins k s π) v i else 0) ∂(iid n F) =
      ∫ v, f v ∂(iid n F) := by
    refine integral_congr_ae (hF.ae_box.mono fun v hv => ?_)
    simp only [f]
    by_cases h : cntOn (Finset.univ.erase i) (Ici s) v = j
    · rw [if_pos h, if_pos h, one_mul]
      by_cases hi : s ≤ v i
      · have hw : vickWins k s π v i := by
          refine ⟨hi, lt_of_le_of_lt ?_ hj⟩
          rw [← h]; unfold cntOn
          refine Finset.card_le_card fun l hl => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, Set.mem_Ici] at hl ⊢
          exact ⟨fun e => beats_irrefl v π i (e ▸ hl.2), hl.1⟩
        have hord : ordStat v (k + 1) ≤ s := by
          rcases hkn.eq_or_lt with e | hkn
          · unfold ordStat; rw [dif_neg (by omega)]; exact hs0.le
          by_contra hc
          have h2 := (le_ordStat_iff v (by omega) (by omega : k + 1 ≤ n) s).1 (not_le.1 hc).le
          rw [cntOn_erase (Ici s) v i, h] at h2
          split_ifs at h2 <;> omega
        unfold critPay
        rw [if_pos hw, if_pos hi, vick_critPrice ha0 ⟨ha.le, hs1⟩ hkn π hv hw, max_eq_left hord]
      · unfold critPay; rw [if_neg fun hw => hi hw.1, if_neg hi]
    · rw [if_neg h, if_neg h, zero_mul]
  have hm : Measurable f := by
    refine Measurable.mul ?_ ?_
    · exact Measurable.ite ((measurable_cntOn _ measurableSet_Ici) (measurableSet_singleton j)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) measurable_const measurable_const
  have hi : Integrable f (iid n F) := by
    refine Integrable.of_bound (C := s) hm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    simp only [f]
    rw [Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_pos hs0, hs0.le]
  rw [h1, integral_update F hi i]
  have h2 : ∫ t, (if s ≤ t then s else 0) ∂F = p * s := by
    have e : (fun t : ℝ => if s ≤ t then s else 0) = (Ici s).indicator fun _ => s := by ext t; simp [Set.indicator]
    rw [e, integral_indicator_const _ measurableSet_Ici, htail, smul_eq_mul]
  have h3 : ∀ v, ∫ t, f (Function.update v i t) ∂F =
      (if cntOn (Finset.univ.erase i) (Ici s) v = j then (1 : ℝ) else 0) * (p * s) := fun v => by
    simp only [f, cntOn_erase_update, Function.update_self]
    rw [integral_const_mul, h2]
  simp_rw [h3]
  rw [integral_mul_const, integral_cntOn F (Finset.univ.erase i) measurableSet_Ici (fun m => if m = j then (1 : ℝ) else 0), htail,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h4 : binE (n - 1) (fun m => if m = j then (1 : ℝ) else 0) p = binP (n - 1) j p := by
    unfold binE
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [h4]

/-! ### The floor against `F_{π₀,1}` -/

/-- **The cutoff `a₀` in Appendix C.2.** The floor is a best common reserve against `F_{π₀,1}` exactly when `a≥a₀`. -/
theorem floor_best_iff (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1) :
    (∀ t ∈ Set.Icc a 1, RV n k 1 (gapLaw a (pZero n k lam) 1) t ≤ RV n k 1 (gapLaw a (pZero n k lam) 1) a) ↔
      aZero n k lam ≤ a := by
  have hp := (pZero_spec hk hkn hlam).1
  have hg := gg_pos (n := n) (k := k) hk hkn hp.1 hp.2.le
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD := mul_pos hn (D_pos (n := n) hk hp.1.le hp.2)
  have e : aZero n k lam ≤ a ↔ 0 ≤ a * gg n k (pZero n k lam) - pZero n k lam * 1 := by
    unfold aZero; rw [div_le_iff₀ hg, mul_one, sub_nonneg]
  have hfl := RV_gap_floor ha1.le one_pos le_rfl hp.1 hp.2.le (n := n) hk hkn
  rw [e]
  constructor
  · intro h
    have h1 := h 1 ⟨ha1.le, le_rfl⟩
    rw [RV_gap_high ha1.le one_pos le_rfl hp.1 hp.2.le ha1 le_rfl le_rfl, hfl] at h1
    exact nonneg_of_mul_nonneg_right (by linarith) hD
  · intro h t ht
    rw [hfl]
    exact RV_gap_le ha1.le one_pos le_rfl hp.1 hp.2.le hk hkn (mul_nonneg hD.le h) ht

/-- **The dash-dotted curves of Figure 2.** The two distributions of Theorem 4 are flat on the same interval `[a,s)`: nature's survival function equals `p` there and
the seller's CDF equals `λ/h(p)`. -/
theorem common_flat (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∀ t ∈ Set.Ico a (sR n k lam a), tail (FR n k lam a) t = pR n k lam a ∧
      Kcdf n k lam (pR n k lam a) (sR n k lam a) t = lam / h n k (pR n k lam a) := by
  have H := resHyp_table (n := n) hk hkn hlam ha0 ha1
  exact fun t ht => ⟨tail_gap_low H.has H.hs0 H.hs1 H.hp0 H.hp1 ht.1 ht.2, by unfold Kcdf; rw [if_pos ht.2]⟩

/-! ### The marginal value of the floor at zero -/

/-- For `a≤a̲` the value is constant, and `∂V/∂a=-nΘ(x)=0` also at `a=0`. -/
theorem hasDerivAt_Vopt_low (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha : a < aLow n k lam) :
    Vopt n k lam a = Vopt n k lam (aLow n k lam) ∧ Theta n k lam (xOpt n k lam a) = 0 ∧
      HasDerivAt (Vopt n k lam) (-(n * Theta n k lam (xOpt n k lam a))) a := by
  have e : ∀ y ≤ aLow n k lam, Vopt n k lam y = Vopt n k lam (aLow n k lam) := fun y hy => by
    obtain ⟨e1, -, e3⟩ := table_low hk hkn hlam hy
    obtain ⟨f1, -, f3⟩ := table_low hk hkn hlam (le_refl (aLow n k lam))
    unfold Vopt; rw [e1, e3, f1, f3]
  have hT : Theta n k lam (xOpt n k lam a) = 0 := by rw [(table_low hk hkn hlam ha.le).1, Theta_aLow hk hkn hlam]
  refine ⟨e a ha.le, hT, ?_⟩
  rw [hT, mul_zero, neg_zero]
  exact (hasDerivAt_const a (Vopt n k lam (aLow n k lam))).congr_of_eventuallyEq
    (by filter_upwards [Iio_mem_nhds ha] with y hy using e y (le_of_lt hy))

/-! ### Rounding for `k=n` -/

/-- **Rounding for `k=n` (from an earlier version of the paper).** Lowering every price by at most `ε`, without going below the floor, adds at most `nε` to the loss of a
common random price against every law. -/
theorem price_round (hn : 1 ≤ n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ℓ : Lottery a 1) (hKP : ℓ.KP = 0) {φ : ℝ → ℝ}
    (mφ : Measurable φ) (hφ : ∀ s ∈ Set.Icc a 1, φ s ∈ Set.Icc a 1) {ε : ℝ} (h : ∀ᵐ s ∂ℓ.KV, φ s ≤ s ∧ s - φ s ≤ ε)
    {F : Measure ℝ} (hF : IsLaw a 1 F) :
    loss lam (lotteryAuction (n := n) ha0 ha1 le_rfl (ℓ.round φ φ mφ mφ hφ hφ)).toMechanism F ≤
      loss lam (lotteryAuction (n := n) ha0 ha1 le_rfl ℓ).toMechanism F + ((n * ε : ℝ) : EReal) := by
  haveI := hF.prob
  haveI := reserve_prob ℓ hKP
  have hKP' : (ℓ.round φ φ mφ mφ hφ hφ).KP = 0 := by change ℓ.KP.map φ = 0; rw [hKP]; simp
  rw [loss_lottery ha0 ha1 le_rfl _ lam hF, loss_lottery ha0 ha1 le_rfl _ lam hF, ← EReal.coe_add, EReal.coe_le_coe_iff,
    lotLoss_reserve _ hKP', lotLoss_reserve _ hKP]
  have i1 := integrable_RV (n := n) (k := n) ℓ (F := F)
  have i2 := integrable_RV (n := n) (k := n) (ℓ.round φ φ mφ mφ hφ hφ) (F := F)
  have e : ∫ s, RV n n 1 F s ∂(ℓ.round φ φ mφ mφ hφ hφ).KV = ∫ s, RV n n 1 F (φ s) ∂ℓ.KV :=
    integral_map mφ.aemeasurable i2.aestronglyMeasurable
  have i3 : Integrable (fun s => RV n n 1 F (φ s)) ℓ.KV := i2.comp_measurable mφ
  have h1 : ∫ s, RV n n 1 F s ∂ℓ.KV ≤ ∫ s, (RV n n 1 F (φ s) + n * ε) ∂ℓ.KV := by
    refine integral_mono_ae i1 (i3.add (integrable_const _)) ?_
    filter_upwards [ℓ.suppV, h] with s hs hl
    have h2 := price_lower hn F (ha0.trans (hφ s hs).1) hl.1
    have h3 := mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  rw [integral_add i3 (integrable_const _), integral_const, probReal_univ, one_smul] at h1
  rw [e]; linarith

/-! ### One uniform draw -/

theorem Gthr_strictMonoOn (H : ThrHyp n k lam a x c) : StrictMonoOn (Gthr n k lam x c) (Set.Icc (erU x c) 1) := by
  have hin : StrictMonoOn (Gthr n k lam x c) (Set.Ioo (erU x c) 1) := fun s hs t ht hst => by
    have hq := qs_strictAntiOn H.hx H.hc (Set.mem_Ici.2 hs.1.le) (Set.mem_Ici.2 ht.1.le) hst
    have q1 := H.qmem hs
    have q2 := H.qmem ht
    have h1 := mul_lt_mul_of_pos_left (HV_strictAntiOn H.hk H.hkn q2 q1 hq) H.hlam
    have h2 := mul_lt_mul_of_pos_left (HP_strictAntiOn H.hk H.hkn q2 q1 hq) H.hlam
    have h3 := J_strictAntiOn (n := n) H.hk H.hkn ⟨q2.1.le, q2.2.le⟩ ⟨q1.1.le, q1.2.le⟩ hq
    have h4 := div_le_div_of_nonneg_left H.hD (J_pos H.hk H.hkn q1.1.le q1.2) h3.le
    unfold Gthr
    refine max_lt (lt_of_lt_of_le h1 (le_max_left _ _)) (lt_of_lt_of_le ?_ (le_max_right _ _))
    unfold GP; linarith
  have hc := H.continuousOn_Gthr
  have hlo : ∀ s ∈ Set.Ico (erU x c) 1, ∀ y ∈ Set.Ioo (erU x c) 1, s < y → Gthr n k lam x c s ≤ Gthr n k lam x c y := by
    intro s hs y hy hsy
    have h1 : Tendsto (Gthr n k lam x c) (𝓝[>] s) (𝓝 (Gthr n k lam x c s)) := by
      refine (hc s ⟨hs.1, hs.2.le⟩).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT hs.2]
      exact nhdsWithin_mono _ fun z hz => ⟨hs.1.trans hz.1.le, hz.2.le⟩
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hsy] with z hz
    exact (hin ⟨hs.1.trans_lt hz.1, hz.2.trans hy.2⟩ hy hz.2).le
  have hhi : ∀ t ∈ Set.Ioc (erU x c) 1, ∀ y ∈ Set.Ioo (erU x c) 1, y < t → Gthr n k lam x c y ≤ Gthr n k lam x c t := by
    intro t ht y hy hyt
    have h1 : Tendsto (Gthr n k lam x c) (𝓝[<] t) (𝓝 (Gthr n k lam x c t)) := by
      refine (hc t ⟨ht.1.le, ht.2⟩).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT ht.1]
      exact nhdsWithin_mono _ fun z hz => ⟨hz.1.le, hz.2.le.trans ht.2⟩
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hyt] with z hz
    exact (hin hy ⟨hy.1.trans hz.1, hz.2.trans_le ht.2⟩ hz.1).le
  intro s hs t ht hst
  obtain ⟨y, h1, h2⟩ := exists_between hst
  obtain ⟨z, h3, h4⟩ := exists_between h2
  have hy : y ∈ Set.Ioo (erU x c) 1 := ⟨hs.1.trans_lt h1, h2.trans_le ht.2⟩
  have hz : z ∈ Set.Ioo (erU x c) 1 := ⟨hy.1.trans h3, h4.trans_le ht.2⟩
  exact (hlo s ⟨hs.1, hst.trans_le ht.2⟩ y hy h1).trans_lt
    ((hin hy hz h3).trans_le (hhi t ⟨hs.1.trans_lt hst, ht.2⟩ z hz h4))

theorem measurable_format {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    Measurable fun s : ℝ => (decide (s ∉ S), s) := by
  refine Measurable.prodMk ?_ measurable_id
  have : (fun s => decide (s ∉ S)) = fun s => if s ∈ S then false else true := by ext s; by_cases h : s ∈ S <;> simp [h]
  rw [this]; exact Measurable.ite hS measurable_const measurable_const

/-- When the format is a function of the threshold, the threshold law determines the law of the coins. -/
theorem coinLaw_eq_map (ℓ : Lottery a b) {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (hV : ∀ᵐ s ∂ℓ.KV, s ∈ S)
    (hP : ∀ᵐ s ∂ℓ.KP, s ∉ S) : (ℓ.KV + ℓ.KP).map (fun s => (decide (s ∉ S), s)) = ℓ.coinLaw := by
  rw [Measure.map_add _ _ (measurable_format hS)]
  unfold Lottery.coinLaw
  congr 1
  · exact Measure.map_congr (hV.mono fun s hs => by simp [hs])
  · exact Measure.map_congr (hP.mono fun s hs => by simp [hs])

/-- The quantile transform of a continuous strictly increasing CDF. -/
theorem exists_quantile {G : ℝ → ℝ} {u : ℝ} (hu1 : u < 1) (hc : ContinuousOn G (Set.Icc u 1))
    (hG : StrictMonoOn G (Set.Icc u 1)) (G0 : G u = 0) (G1 : G 1 = 1) (T : Measure ℝ) [IsProbabilityMeasure T]
    (aeT : ∀ᵐ s ∂T, s ∈ Set.Ioo u 1) (hcdf : ∀ t ∈ Set.Ico u 1, T.real (Iic t) = G t) :
    ∃ Q : ℝ → ℝ, Measurable Q ∧
      (∀ U ∈ Set.Ioo (0 : ℝ) 1, Q U ∈ Set.Ioo u 1 ∧ G (Q U) = U ∧ ∀ s ∈ Set.Icc u 1, G s = U → s = Q U) ∧
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map Q = T := by
  have ex : ∀ U : ℝ, ∃ s ∈ Set.Icc u 1, G s = max 0 (min U 1) := fun U =>
    intermediate_value_Icc hu1.le hc
      (by change _ ∈ Set.Icc (G u) (G 1); rw [G0, G1]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
  choose Q hQ hQG using ex
  have hQm : Monotone Q := fun U W hUW => (hG.le_iff_le (hQ U) (hQ W)).1 (by
    rw [hQG, hQG]; exact max_le_max_left _ (min_le_min_right _ hUW))
  have hQU : ∀ U ∈ Set.Ioo (0 : ℝ) 1, G (Q U) = U := fun U hU => by
    rw [hQG, min_eq_left hU.2.le, max_eq_right hU.1.le]
  refine ⟨Q, hQm.measurable, fun U hU => ⟨⟨?_, ?_⟩, hQU U hU, fun s hs h => hG.injOn hs (hQ U) (h.trans (hQU U hU).symm)⟩, ?_⟩
  · refine lt_of_le_of_ne (hQ U).1 fun h => ?_
    have := hQU U hU; rw [← h, G0] at this; exact hU.1.ne this
  · refine lt_of_le_of_ne (hQ U).2 fun h => ?_
    have := hQU U hU; rw [h, G1] at this; exact hU.2.ne' this
  haveI : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  haveI : IsProbabilityMeasure ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map Q) :=
    Measure.isProbabilityMeasure_map hQm.measurable.aemeasurable
  -- the threshold
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hQm.measurable measurableSet_Iic, Measure.restrict_apply (hQm.measurable measurableSet_Iic)]
  rcases lt_or_ge t u with h | h
  · have e1 : Q ⁻¹' Iic t ∩ Set.Ioo 0 1 = ∅ := by
      ext U; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact fun h1 => absurd (h1.1.trans_lt h) (not_lt.2 (hQ U).1)
    rw [e1, measure_empty]; symm
    have hz := ae_iff.1 aeT
    refine measure_mono_null (fun s hs => ?_) hz
    exact fun hs' => absurd (lt_of_le_of_lt hs h) (not_lt.2 hs'.1.le)
  rcases lt_or_ge t 1 with h2 | h2
  · have ht : t ∈ Set.Icc u 1 := ⟨h, h2.le⟩
    have g0 : 0 ≤ G t := by rw [← G0]; exact hG.monotoneOn ⟨le_rfl, hu1.le⟩ ht h
    have g1 : G t < 1 := by rw [← G1]; exact hG ht ⟨hu1.le, le_rfl⟩ h2
    have e1 : Q ⁻¹' Iic t ∩ Set.Ioo 0 1 = Set.Ioc 0 (G t) := by
      ext U; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
      constructor
      · rintro ⟨h3, h4⟩
        refine ⟨h4.1, ?_⟩
        rw [← hQU U h4]; exact hG.monotoneOn (hQ U) ht h3
      · rintro ⟨h3, h4⟩
        have h5 : U ∈ Set.Ioo (0 : ℝ) 1 := ⟨h3, h4.trans_lt g1⟩
        exact ⟨(hG.le_iff_le (hQ U) ht).1 (by rw [hQU U h5]; exact h4), h5⟩
    have e2 : T.real (Iic t) = G t := hcdf t ⟨h, h2⟩
    rw [e1, Real.volume_Ioc, sub_zero, ← e2]
    exact ofReal_measureReal
  · have e1 : Q ⁻¹' Iic t ∩ Set.Ioo 0 1 = Set.Ioo 0 1 := by
      refine Set.inter_eq_right.2 fun U _ => ?_
      exact (hQ U).2.trans h2
    rw [e1, Real.volume_Ioo]; symm
    have : T (Iic t) = 1 := by
      rw [prob_compl_eq_zero_iff measurableSet_Iic |>.symm]
      exact ae_iff.1 (aeT.mono fun s hs => show s ∈ Iic t from hs.2.le.trans h2)
    rw [this]; simp

/-- **Implementation by one uniform draw** (after the proof of Theorem 1). `G` has a continuous-range inverse `Q=G⁻¹` on `(0,1)`. Drawing `U`
uniformly, setting the threshold to `Q(U)` and choosing `Vick` when it lies in `S` (where the first term in (A-5) is the larger one) yields
exactly the joint law of format and threshold used by the auction. -/
theorem uniform_implementation (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : FormatRule n k lam (xOpt n k lam a) (cOpt n k lam a) S) :
    ∃ Q : ℝ → ℝ, Measurable Q ∧
      (∀ U ∈ Set.Ioo (0 : ℝ) 1, Q U ∈ Set.Ioo (uOpt n k lam a) 1 ∧
        Gthr n k lam (xOpt n k lam a) (cOpt n k lam a) (Q U) = U ∧
        ∀ s ∈ Set.Icc (uOpt n k lam a) 1, Gthr n k lam (xOpt n k lam a) (cOpt n k lam a) s = U → s = Q U) ∧
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun U => (decide (Q U ∉ S), Q U)) =
        (thrLottery (thrHyp_opt (a := a) hk hkn hlam ha1) hS).coinLaw := by
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hu := erU_table (a := a) hk hkn hlam
  have aeV := H.ae_KV hS
  have aeP := H.ae_KP hS
  haveI : IsProbabilityMeasure ((thrLottery H hS).KV + (thrLottery H hS).KP) := (thrLottery H hS).prob
  obtain ⟨Q, h1, h2, h3⟩ := exists_quantile H.u_lt_one H.continuousOn_Gthr (Gthr_strictMonoOn H) H.Gthr_u H.Gthr_one
    ((thrLottery H hS).KV + (thrLottery H hS).KP)
    (by rw [ae_add_measure_iff]; exact ⟨aeV.mono fun s hs => hs.1, aeP.mono fun s hs => hs.1⟩)
    (fun t ht => H.cdf_eq_Gthr hS ht)
  refine ⟨Q, h1, by rw [← hu]; exact h2, ?_⟩
  rw [← coinLaw_eq_map (thrLottery H hS) hS.meas (aeV.mono fun s hs => hs.2) (aeP.mono fun s hs => hs.2), ← h3,
    Measure.map_map (measurable_format hS.meas) h1]
  rfl

/-! ### The maximizer of `Φ` -/

/-- **Appendix D.4, optimizing the bound.** For `a>a̲` there is exactly one `z` with `aπ₀<z<min{a,π₀}` and `Θ(z)=Θ(z/a)`, and it is the unique
maximizer of `Φ` on `[aπ₀,π₀]`. -/
theorem PhiS_unique (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 < a) (ha1 : a < 1) (hr : aLow n k lam < a) :
    ∃ z₀ ∈ Set.Ioo (a * pZero n k lam) (min a (pZero n k lam)), Theta n k lam z₀ = Theta n k lam (z₀ / a) ∧
      (∀ z ∈ Set.Ioo (a * pZero n k lam) (min a (pZero n k lam)), Theta n k lam z = Theta n k lam (z / a) → z = z₀) ∧
      ∀ z ∈ Set.Icc (a * pZero n k lam) (pZero n k lam), z ≠ z₀ → PhiS n k lam a z < PhiS n k lam a z₀ := by
  have hp0 := (pZero_spec hk hkn hlam).1
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨z₀, a1, a2, a3, hmax⟩ := PhiS_max hk hkn hlam ha0 ha1 hr
  set p₀ := pZero n k lam
  have hl0 : 0 < a * p₀ := mul_pos ha0 hp0.1
  -- the derivative
  have dlow : ∀ z, 0 < z → z < a → HasDerivAt (PhiS n k lam a) (n * (Theta n k lam (z / a) - Theta n k lam z)) z :=
    fun z hz hzd => by
    have h1 := (hasDerivAt_EE (n := n) (k := k) (lam := lam) (div_pos hz ha0)).comp z ((hasDerivAt_id z).div_const a)
    have h2 : HasDerivAt (fun z => EE n k lam z - a * EE n k lam (z / a) + a * (k * (lam - 1)))
        (n * (Theta n k lam (z / a) - Theta n k lam z)) z := by
      refine ((((hasDerivAt_EE hz)).sub (h1.const_mul a)).add_const (a * (k * (lam - 1)))).congr_deriv ?_
      field_simp; ring
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hzd] with y hy
    unfold PhiS; rw [min_eq_right ((div_le_one ha0).2 (le_of_lt hy))]
  have mup : StrictMonoOn (Theta n k lam) (Set.Ioc 0 p₀) := fun q hq q' hq' hlt => by
    refine strictMonoOn_of_deriv_pos (convex_Icc q q')
      (fun t ht => (hasDerivAt_Theta hk (hq.1.trans_le ht.1)).continuousAt.continuousWithinAt) (fun t ht => ?_)
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    rw [interior_Icc] at ht
    have ht0 := hq.1.trans ht.1
    have ht1 : t < p₀ := ht.2.trans_le hq'.2
    rw [(hasDerivAt_Theta hk ht0).deriv, dD_eq hk hkn ht0 (ht1.trans hp0.2)]
    have h2 := h_strictMonoOn hk hkn ⟨ht0.le, ht1.trans hp0.2⟩ ⟨hp0.1.le, hp0.2⟩ ht1
    rw [(pZero_spec hk hkn hlam).2] at h2
    have h3 := div_pos (D_pos (n := n) hk ht0.le (ht1.trans hp0.2)) ht0
    have : lam * (D n k t / t) - h n k t * D n k t / t = (lam - h n k t) * (D n k t / t) := by ring
    rw [this]; exact mul_pos (sub_pos.2 h2) h3
  have mdn : StrictAntiOn (Theta n k lam) (Set.Icc p₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hasDerivAt_Theta hk (hp0.1.trans_le ht.1)).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_Theta hk (hp0.1.trans ht.1)).deriv]
    exact Theta'_neg hk hkn hlam ht.1 ht.2
  have uniq : ∀ z ∈ Set.Ioo (a * p₀) (min a p₀), ∀ w ∈ Set.Ioo (a * p₀) (min a p₀), z < w →
      Theta n k lam z = Theta n k lam (z / a) → Theta n k lam w = Theta n k lam (w / a) → False := fun z hz w hw hzw e1 e2 => by
    have g1 := mup ⟨hl0.trans hz.1, (hz.2.trans_le (min_le_right _ _)).le⟩ ⟨hl0.trans hw.1, (hw.2.trans_le (min_le_right _ _)).le⟩ hzw
    have m : ∀ y ∈ Set.Ioo (a * p₀) (min a p₀), y / a ∈ Set.Icc p₀ 1 := fun y hy =>
      ⟨(le_div_iff₀ ha0).2 (by linarith [hy.1]), (div_le_one ha0).2 (hy.2.trans_le (min_le_left _ _)).le⟩
    have g2 := mdn (m z hz) (m w hw) (div_lt_div_of_pos_right hzw ha0)
    linarith
  -- maximizers in the interior solve the equation
  have crit : ∀ z ∈ Set.Ioo (a * p₀) (min a p₀), (∀ y ∈ Set.Icc (a * p₀) p₀, PhiS n k lam a y ≤ PhiS n k lam a z) →
      Theta n k lam z = Theta n k lam (z / a) := fun z hz hm => by
    have hloc : IsLocalMax (PhiS n k lam a) z := by
      filter_upwards [Ioo_mem_nhds hz.1 (hz.2.trans_le (min_le_right _ _))] with y hy using hm y ⟨hy.1.le, hy.2.le⟩
    have h1 := hloc.hasDerivAt_eq_zero (dlow z (hl0.trans hz.1) (hz.2.trans_le (min_le_left _ _)))
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hn.ne'
    · linarith
  have hz₀ : z₀ ∈ Set.Ioo (a * p₀) (min a p₀) := ⟨a1, lt_min a2 a3⟩
  have e0 := crit z₀ hz₀ hmax
  have hT1 : Theta n k lam 1 = 0 := by unfold Theta; rw [D_one hkn, I_one]; ring
  refine ⟨z₀, hz₀, e0, fun z hz e => ?_, fun z hz hne => lt_of_le_of_ne (hmax z hz) fun heq => ?_⟩
  · rcases lt_trichotomy z z₀ with h | h | h
    · exact (uniq z hz z₀ hz₀ h e e0).elim
    · exact h
    · exact (uniq z₀ hz₀ z hz h e0 e).elim
  have hmz : ∀ y ∈ Set.Icc (a * p₀) p₀, PhiS n k lam a y ≤ PhiS n k lam a z := fun y hy => by rw [heq]; exact hmax y hy
  rcases hz.1.eq_or_lt with h | h
  · -- left end
    have hzd : z < a := by rw [← h]; exact mul_lt_of_lt_one_right ha0 hp0.2
    have hzp : z < p₀ := by rw [← h]; exact mul_lt_of_lt_one_left hp0.1 ha1
    have h1 : 0 < n * (Theta n k lam (z / a) - Theta n k lam z) := by
      have : z / a = p₀ := by rw [← h]; exact mul_div_cancel_left₀ _ ha0.ne'
      rw [this]
      exact mul_pos hn (sub_pos.2 (Theta_lt_pZero hk hkn hlam (by rw [← h]; exact hl0) (hzd.le.trans ha1.le) hzp.ne))
    obtain ⟨y, hy, hy1⟩ := exists_gt_right (dlow z (by rw [← h]; exact hl0) hzd) h1 hzp
    exact not_le.2 hy1 (hmz y ⟨hz.1.trans hy.1.le, hy.2.le⟩)
  rcases lt_or_ge z (min a p₀) with h2 | h2
  · have h3 := crit z ⟨h, h2⟩ hmz
    rcases lt_trichotomy z z₀ with h4 | h4 | h4
    · exact uniq z ⟨h, h2⟩ z₀ hz₀ h4 h3 e0
    · exact hne h4
    · exact uniq z₀ hz₀ z ⟨h, h2⟩ h4 e0 h3
  have hz0 : 0 < z := hl0.trans h
  rcases lt_trichotomy z a with h3 | h3 | h3
  · -- `z=π₀<a`
    have h4 : z = p₀ := by
      rcases min_choice a p₀ with h5 | h5
      · rw [h5] at h2; linarith
      · rw [h5] at h2; exact le_antisymm hz.2 h2
    have h5 : n * (Theta n k lam (z / a) - Theta n k lam z) < 0 := by
      refine mul_neg_of_pos_of_neg hn (sub_neg.2 ?_)
      rw [h4]
      exact Theta_lt_pZero hk hkn hlam (div_pos hp0.1 ha0) ((div_le_one ha0).2 (h4 ▸ h3.le))
        (ne_of_gt ((lt_div_iff₀ ha0).2 (mul_lt_of_lt_one_right hp0.1 ha1)))
    obtain ⟨y, hy, hy1⟩ := exists_gt_left (dlow z hz0 h3) h5 h
    exact not_le.2 hy1 (hmz y ⟨hy.1.le, hy.2.le.trans hz.2⟩)
  · -- `z=a`: compare with nearby smaller values through the smooth formula
    have h1 := (hasDerivAt_EE (n := n) (k := k) (lam := lam) (div_pos hz0 ha0)).comp z ((hasDerivAt_id z).div_const a)
    have h4 : HasDerivAt (fun z => EE n k lam z - a * EE n k lam (z / a) + a * (k * (lam - 1)))
        (n * (Theta n k lam (z / a) - Theta n k lam z)) z := by
      refine ((((hasDerivAt_EE hz0)).sub (h1.const_mul a)).add_const (a * (k * (lam - 1)))).congr_deriv ?_
      field_simp; ring
    have h5 : n * (Theta n k lam (z / a) - Theta n k lam z) < 0 := by
      refine mul_neg_of_pos_of_neg hn (sub_neg.2 ?_)
      rw [h3, div_self ha0.ne', hT1]
      exact (Theta_pos_iff hk hkn hlam ⟨ha0, ha1⟩).2 hr
    obtain ⟨y, hy, hy1⟩ := exists_gt_left h4 h5 h
    have e : ∀ w ≤ a, PhiS n k lam a w = EE n k lam w - a * EE n k lam (w / a) + a * (k * (lam - 1)) := fun w hw => by
      unfold PhiS; rw [min_eq_right ((div_le_one ha0).2 hw)]
    rw [← e z h3.le, ← e y (hy.2.le.trans h3.le)] at hy1
    exact not_le.2 hy1 (hmz y ⟨hy.1.le, hy.2.le.trans hz.2⟩)
  · -- `z>a`
    have h4 : HasDerivAt (PhiS n k lam a) (-(n * Theta n k lam z)) z := by
      refine (((hasDerivAt_EE hz0).sub_const (a * EE n k lam 1)).add_const (a * (k * (lam - 1)))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h3] with y hy
      unfold PhiS; rw [min_eq_left ((one_le_div ha0).2 (le_of_lt hy))]
    have h5 : -(n * Theta n k lam z) < 0 :=
      neg_neg_of_pos (mul_pos hn ((Theta_pos_iff hk hkn hlam ⟨hz0, hz.2.trans_lt hp0.2⟩).2 (hr.trans h3)))
    obtain ⟨y, hy, hy1⟩ := exists_gt_left h4 h5 h
    exact not_le.2 hy1 (hmz y ⟨hy.1.le, hy.2.le.trans hz.2⟩)

/-! ### Theorem 1 in the original units -/

/-- **Theorem 1 on `[a,b]`.** Let `0≤a<b`. Take the thresholds and nature's law of Theorem 1 for the interval `[a/b,1]`. Multiplying both by `b` gives a saddle point
with value `bV(λ,a/b)`: the auction is truthful for every realization of its coins, the law is its unique worst case and a worst case of every
optimal mechanism. -/
theorem theorem1_units (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha : 0 ≤ a) (hab : a < b) {S : Set ℝ}
    (hS : FormatRule n k lam (xOpt n k lam (a / b)) (cOpt n k lam (a / b)) S) :
    ∃ (hb : 0 < b) (ha1 : a / b < 1) (e1 : a = b * (a / b)) (e2 : b = b * 1),
      let M := lotteryAuction (n := n) ha hab.le hkn.le ((thrLottery (thrHyp_opt (a := a / b) hk hkn hlam ha1) hS).scale hb e1 e2)
      let F := (Fstar n k lam (a / b)).map fun t => b * t
      let V : EReal := ((b * Vopt n k lam (a / b) : ℝ) : EReal)
      M.ExPostTruthful ∧ IsLaw a b F ∧ loss lam M.toMechanism F = V ∧
      (∀ F' ∈ Laws a b, loss lam M.toMechanism F' ≤ V) ∧
      (∀ F' ∈ Laws a b, loss lam M.toMechanism F' = V → F' = F) ∧
      (∀ M' : Mechanism n k a b, V ≤ loss lam M' F) ∧
      value lam (univ : Set (Mechanism n k a b)) = V ∧ IsOptimal lam univ M.toMechanism ∧
      ∀ M' : Mechanism n k a b, IsOptimal lam univ M' → loss lam M' F = V ∧ worstLoss lam M' = V := by
  have hb : 0 < b := ha.trans_lt hab
  have ha0 : 0 ≤ a / b := div_nonneg ha hb.le
  have ha1 : a / b < 1 := (div_lt_one hb).2 hab
  have e1 : a = b * (a / b) := by field_simp
  have e2 : b = b * 1 := (mul_one b).symm
  refine ⟨hb, ha1, e1, e2, ?_⟩
  intro M F V
  set ℓ := thrLottery (thrHyp_opt (a := a / b) hk hkn hlam ha1) hS
  obtain ⟨-, t2, t3, t4, t5, t6, t7, t8⟩ := theorem1 (n := n) hk hkn hlam ha0 ha1 hS
  have hFs := (theorem1_law (n := n) (a := a / b) hk hkn hlam ha1).1
  have hV : V = (b : EReal) * ((Vopt n k lam (a / b) : ℝ) : EReal) := EReal.coe_mul _ _
  have hM : (lotteryAuction (n := n) ha0 ha1.le hkn.le ℓ).toMechanism.scale b hb e1 e2 = M.toMechanism :=
    scale_lotteryAuction hb e1 e2 ha0 ha1.le hkn.le ha hab.le ℓ
  have hbn : (0 : EReal) ≤ (b : EReal) := EReal.coe_nonneg.2 hb.le
  -- every law and mechanism on `[a,b]` is a scaled one
  have hlaw : ∀ F' ∈ Laws a b, ∃ F₀ ∈ Laws (a / b) 1, F' = F₀.map fun t => b * t := fun F' hF' => by
    refine ⟨F'.map fun t => b⁻¹ * t, isLaw_scale (inv_pos.2 hb) (ha_inv hb e1 e2) (hb_inv hb e1 e2) hF', ?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have : (fun t => b * t) ∘ (fun t => b⁻¹ * t) = id := funext fun t => mul_inv_cancel_left₀ hb.ne' t
    rw [this, Measure.map_id]
  have hcan : ∀ y z : EReal, (b : EReal) * y = (b : EReal) * z → y = z := fun y z h => by
    rw [← EReal.inv_mul_cancel_coe hb y, h, EReal.inv_mul_cancel_coe hb]
  have hls : ∀ F₀ ∈ Laws (a / b) 1, loss lam M.toMechanism (F₀.map fun t => b * t) =
      (b : EReal) * loss lam (lotteryAuction (n := n) ha0 ha1.le hkn.le ℓ).toMechanism F₀ := fun F₀ hF₀ => by
    rw [← hM]; exact loss_scale hb e1 e2 ha1.le hkn.le _ hF₀
  have hall : ∀ M' : Mechanism n k a b, V ≤ loss lam M' F := fun M' => by
    rw [hV, ← scale_inv' hb e1 e2 M']
    refine le_trans ?_ (loss_scale (lam := lam) hb e1 e2 ha1.le hkn.le _ hFs).ge
    exact mul_le_mul_of_nonneg_left (t5 _) hbn
  have hup : ∀ F' ∈ Laws a b, loss lam M.toMechanism F' ≤ V := fun F' hF' => by
    obtain ⟨F₀, hF₀, rfl⟩ := hlaw F' hF'
    rw [hls F₀ hF₀, hV]; exact mul_le_mul_of_nonneg_left (t3 F₀ hF₀) hbn
  have hval : value lam (univ : Set (Mechanism n k a b)) = V := by
    rw [value_scale hb e1 e2 ha1.le hkn.le (classScale_univ hb e1 e2), t6, hV]
  have hFl : IsLaw a b F := isLaw_scale hb e1 e2 hFs
  refine ⟨lotteryAuction_truthful ha hab.le hkn.le _, hFl, ?_, hup, fun F' hF' h => ?_, hall, hval, ?_, fun M' hM' => ?_⟩
  · rw [hls _ hFs, hV]; congr 1
  · obtain ⟨F₀, hF₀, rfl⟩ := hlaw F' hF'
    rw [hls F₀ hF₀, hV] at h
    rw [t4 F₀ hF₀ (hcan _ _ h)]
  · rw [← hM, isOptimal_scale hb e1 e2 ha1.le hkn.le (classScale_univ hb e1 e2)]; exact t7
  · have h1 : worstLoss lam M' = V := hM'.2.trans hval
    exact ⟨le_antisymm ((le_iSup₂ (f := fun F (_ : F ∈ Laws a b) => loss lam M' F) F hFl).trans h1.le) (hall M'), h1⟩

end RMUA
