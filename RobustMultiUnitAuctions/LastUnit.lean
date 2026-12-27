import RobustMultiUnitAuctions.ReserveStatics

/-!
# Conditioning on the last unit (Section 6.2 and Appendix D.2): the auction and its revenue

`lastWins k a t π` runs the no-reserve auction with one additional requirement: if exactly `k-1` rivals
bid at least `t`, the buyer must bid at least `t` to win.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam p q t s : ℝ}

/-- The modified no-reserve auction. -/
def lastWins (k : ℕ) (a t : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  vickWins k a π v i ∧ (cntOn (Finset.univ.erase i) (Ici t) v = k - 1 → t ≤ v i)

theorem monoRule_last (π : Equiv.Perm (Fin n)) : MonoRule a b (lastWins k s t π) := by
  intro v i r hr z hz hrz hw
  refine ⟨monoRule_vick π v i r hr z hz hrz hw.1, fun h => ?_⟩
  have h1 := hw.2
  rw [cntOn_erase_update] at h h1
  simp only [Function.update_self] at h1 ⊢
  exact (h1 h).trans hrz

theorem lastWins_cap (hkn : k ≤ n) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    {i | lastWins k s t π v i}.ncard ≤ k := by
  refine (Set.ncard_le_ncard (fun i hi => hi.1) (Set.toFinite {i | vickWins k s π v i})).trans ?_
  rw [ncard_vickWins]; exact min_le_right _ _

/-- The change in total revenue (D-1). -/
noncomputable def gainR (k : ℕ) (t : ℝ) (v : Fin n → ℝ) : ℝ :=
  (if cnt (Ici t) v = k then (k : ℝ) * (t - ordStat v (k + 1)) else 0) -
    (if cnt (Ici t) v = k - 1 then ordStat v (k + 1) else 0)

theorem high_vickWins (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ box n a b)
    (hN : cnt (Ici t) v ≤ k) {i : Fin n} (hi : t ≤ v i) : vickWins k a π v i := by
  classical
  refine ⟨(hv i).1, ?_⟩
  have h1 := cntOn_erase (Ici t) v i
  rw [if_pos (show v i ∈ Ici t from hi)] at h1
  refine lt_of_le_of_lt (Finset.card_le_card (t := (Finset.univ.erase i).filter fun j => v j ∈ Ici t)
    fun j hj => ?_) (?_ : cntOn (Finset.univ.erase i) (Ici t) v < k)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hji : j ≠ i := by rintro rfl; exact absurd hj.2 (beats_irrefl _ _ _)
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_Ici]
    refine ⟨hji, ?_⟩
    rcases hj.2 with h3 | h3
    · exact hi.trans h3.le
    · exact hi.trans h3.1.ge
  · omega

open scoped Classical in
/-- Critical payment of a winner in the modified auction. -/
theorem last_critPay (ha : 0 ≤ a) (hab : a ≤ b) (hk : 1 ≤ k) (hkn : k < n) (hat : a ≤ t) (htb : t ≤ b)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ box n a b) (i : Fin n) :
    critPay a b (lastWins k a t π) v i = critPay a b (vickWins k a π) v i +
      if vickWins k a π v i ∧ cntOn (Finset.univ.erase i) (Ici t) v = k - 1 then
        (if t ≤ v i then t - ordStat v (k + 1) else -ordStat v (k + 1)) else 0 := by
  classical
  have hw0 : ordStat v (k + 1) ∈ Set.Icc a b := ordStat_mem_Icc hv (by omega) (by omega)
  by_cases hV : vickWins k a π v i
  swap
  · have : ¬ lastWins k a t π v i := fun h => hV h.1
    unfold critPay; simp [hV, this]
  have hcrit := vick_critPrice ha ⟨le_rfl, hab⟩ hkn.le π hv hV
  rw [max_eq_right hw0.1] at hcrit
  have hpV : critPay a b (vickWins k a π) v i = ordStat v (k + 1) := by
    unfold critPay; rw [if_pos hV, hcrit]
  rw [hpV]
  by_cases hc : cntOn (Finset.univ.erase i) (Ici t) v = k - 1
  · rw [if_pos ⟨hV, hc⟩]
    by_cases ht : t ≤ v i
    · have hL : lastWins k a t π v i := ⟨hV, fun _ => ht⟩
      rw [if_pos ht]
      unfold critPay; rw [if_pos hL]
      have hN : cnt (Ici t) v = k := by
        have := cntOn_erase (Ici t) v i
        rw [hc, if_pos (show v i ∈ Ici t from ht)] at this; omega
      have hwt : ordStat v (k + 1) < t := by
        by_contra hcon; push Not at hcon
        have := (le_ordStat_iff v (by omega) (by omega) t).1 hcon; omega
      have hmem : ∀ r, r ∈ {r | r ∈ Set.Icc a b ∧ lastWins k a t π (Function.update v i r) i} ↔
          r ∈ Set.Icc a b ∧ vickWins k a π (Function.update v i r) i ∧ t ≤ r := fun r => by
        simp only [Set.mem_setOf_eq, lastWins, cntOn_erase_update, hc, Function.update_self, true_imp_iff]
      have htm : t ∈ {r | r ∈ Set.Icc a b ∧ lastWins k a t π (Function.update v i r) i} := by
        rw [hmem]
        refine ⟨⟨hat, htb⟩, ?_, le_rfl⟩
        have hne : {r | r ∈ Set.Icc a b ∧ vickWins k a π (Function.update v i r) i}.Nonempty :=
          ⟨v i, hv i, by rwa [Function.update_eq_self]⟩
        obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt hne (hcrit.trans_lt hwt)
        exact monoRule_vick π v i r hr.1 t ⟨hat, htb⟩ hrt.le hr.2
      have : sInf {r | r ∈ Set.Icc a b ∧ lastWins k a t π (Function.update v i r) i} = t :=
        le_antisymm (csInf_le (critSet_bddBelow v i) htm)
          (le_csInf ⟨t, htm⟩ fun r hr => ((hmem r).1 hr).2.2)
      rw [this]; ring
    · have hL : ¬ lastWins k a t π v i := fun h => ht (h.2 hc)
      rw [if_neg ht]; unfold critPay; rw [if_neg hL]; ring
  · have hL : lastWins k a t π v i := ⟨hV, fun h => absurd h hc⟩
    rw [if_neg (fun h => hc h.2), add_zero]
    unfold critPay; rw [if_pos hL, ← hcrit]
    congr 1; ext r
    simp only [Set.mem_setOf_eq, lastWins, cntOn_erase_update]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun h' => absurd h' hc⟩⟩

/-- **Equation (D-1)**: the realized change in total revenue. -/
theorem last_revenue (ha : 0 ≤ a) (hab : a ≤ b) (hk : 1 ≤ k) (hkn : k < n) (hat : a ≤ t) (htb : t ≤ b)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ box n a b) :
    ∑ i, critPay a b (lastWins k a t π) v i =
      ∑ i, critPay a b (vickWins k a π) v i + gainR k t v := by
  classical
  simp_rw [last_critPay ha hab hk hkn hat htb π hv]
  rw [Finset.sum_add_distrib]
  congr 1
  set w := ordStat v (k + 1)
  have hriv : ∀ i, cnt (Ici t) v = cntOn (Finset.univ.erase i) (Ici t) v + if t ≤ v i then 1 else 0 :=
    fun i => cntOn_erase (Ici t) v i
  have hcnt : cnt (Ici t) v = #(Finset.univ.filter fun i => t ≤ v i) := by unfold cnt; congr
  unfold gainR
  by_cases h1 : cnt (Ici t) v = k
  · rw [if_pos h1, if_neg (by omega), sub_zero]
    have : ∀ i, (if vickWins k a π v i ∧ cntOn (Finset.univ.erase i) (Ici t) v = k - 1 then
        (if t ≤ v i then t - w else -w) else 0) = if t ≤ v i then t - w else 0 := by
      intro i
      have := hriv i
      by_cases ht : t ≤ v i
      · rw [if_pos ht] at this
        rw [if_pos ⟨high_vickWins π hv h1.le ht, by omega⟩, if_pos ht, if_pos ht]
      · rw [if_neg ht] at this
        rw [if_neg (fun h => by omega), if_neg ht]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_filter, Finset.sum_const, ← hcnt, h1,
      nsmul_eq_mul]
  by_cases h2 : cnt (Ici t) v = k - 1
  · rw [if_neg h1, if_pos h2, zero_sub]
    have : ∀ i, (if vickWins k a π v i ∧ cntOn (Finset.univ.erase i) (Ici t) v = k - 1 then
        (if t ≤ v i then t - w else -w) else 0) = if vickWins k a π v i ∧ ¬ t ≤ v i then -w else 0 := by
      intro i
      have := hriv i
      by_cases ht : t ≤ v i
      · rw [if_pos ht] at this
        rw [if_neg (fun h => by omega), if_neg (fun h => h.2 ht)]
      · rw [if_neg ht] at this
        by_cases hV : vickWins k a π v i
        · rw [if_pos ⟨hV, by omega⟩, if_neg ht, if_pos ⟨hV, ht⟩]
        · rw [if_neg (fun h => hV h.1), if_neg (fun h => hV h.1)]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_filter, Finset.sum_const]
    have hcard : #(Finset.univ.filter fun i => vickWins k a π v i ∧ ¬ t ≤ v i) = 1 := by
      have e1 : #(Finset.univ.filter fun i => vickWins k a π v i) = k := by
        have h3 := ncard_vickWins (k := k) (s := a) π v
        have h4 : cnt (Ici a) v = n := by
          have h5 : (Finset.univ.filter fun i => v i ∈ Ici a) = Finset.univ := by
            ext i; simpa using (hv i).1
          have h6 : cnt (Ici a) v = #(Finset.univ.filter fun i => v i ∈ Ici a) := by unfold cnt; congr
          rw [h6, h5]; simp
        rw [h4, min_eq_right hkn.le] at h3
        refine Eq.trans ?_ h3
        rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
      have e2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i => vickWins k a π v i)
        (fun i => t ≤ v i)
      rw [Finset.filter_filter, Finset.filter_filter, e1] at e2
      have e3 : (Finset.univ.filter fun i => vickWins k a π v i ∧ t ≤ v i) =
          Finset.univ.filter fun i => t ≤ v i := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨high_vickWins π hv (by omega) h, h⟩⟩
      rw [e3, ← hcnt, h2] at e2; omega
    rw [hcard, one_smul]
  · rw [if_neg h1, if_neg h2, sub_zero]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
    have h3 := hriv i
    have h4 := h.2
    by_cases ht : t ≤ v i
    · rw [if_pos ht] at h3; omega
    · rw [if_neg ht] at h3; omega

/-! ### Expected gain -/

theorem measurable_gainR : Measurable fun v : Fin n → ℝ => gainR k t v := by
  have h1 := measurable_cnt (n := n) (S := Ici t) measurableSet_Ici
  have h2 := measurable_ordStat (n := n) (k + 1)
  exact (Measurable.ite (h1 (measurableSet_singleton k)) ((measurable_const.sub h2).const_mul _)
    measurable_const).sub (Measurable.ite (h1 (measurableSet_singleton (k - 1))) h2 measurable_const)

theorem abs_gainR_le (ha : 0 ≤ a) (hb : b ≤ 1) (hk : 1 ≤ k) (hkn : k < n) (htb : t ≤ b)
    {v : Fin n → ℝ} (hv : v ∈ box n a b) : |gainR k t v| ≤ k := by
  have hw0 : ordStat v (k + 1) ∈ Set.Icc a b := ordStat_mem_Icc hv (by omega) (by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold gainR
  by_cases h1 : cnt (Ici t) v = k
  · rw [if_pos h1, if_neg (by omega), sub_zero]
    have hwt : ordStat v (k + 1) < t := by
      by_contra hcon; push Not at hcon
      have := (le_ordStat_iff v (by omega) (by omega) t).1 hcon; omega
    rw [abs_of_nonneg (by nlinarith [hw0.1])]; nlinarith [hw0.1]
  · rw [if_neg h1]
    split_ifs
    · rw [zero_sub, abs_neg, abs_of_nonneg (ha.trans hw0.1)]; linarith [hw0.2]
    · simp

theorem integrable_gainR (ha : 0 ≤ a) (hb : b ≤ 1) (hk : 1 ≤ k) (hkn : k < n) (htb : t ≤ b)
    {F : Measure ℝ} (hF : IsLaw a b F) : Integrable (fun v => gainR k t v) (iid n F) := by
  haveI := hF.prob
  exact Integrable.of_bound (C := k) measurable_gainR.aestronglyMeasurable
    (hF.ae_box.mono fun v hv => abs_gainR_le ha hb hk hkn htb hv)

/-- The leading part of the gain: `k(t-a)1{j=k}-a1{j=k-1}`. -/
noncomputable def gainφ (k : ℕ) (a t : ℝ) (j : ℕ) : ℝ :=
  (if j = k then (k : ℝ) * (t - a) else 0) - if j = k - 1 then a else 0

/-- `E gainφ(Bin(n,q)) = n P_{k-1}(q) (qt - a g_{k-1}(q))`, the gain in Section 6.2 without the factor `β`. -/
theorem binE_gainφ (hk : 1 ≤ k) (hkn : k < n) (q : ℝ) :
    binE n (gainφ k a t) q = n * binP (n - 1) (k - 1) q * (q * t - a * gj n k (k - 1) q) := by
  have e1 : binE n (gainφ k a t) q = k * (t - a) * binP n k q - a * binP n (k - 1) q := by
    unfold binE gainφ
    simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_range]
    rw [if_pos (by omega), if_pos (by omega)]
  have e2 : (k : ℝ) * binP n k q = n * q * binP (n - 1) (k - 1) q := by
    unfold binP
    have h1 : k * n.choose k = n * (n - 1).choose (k - 1) := by
      have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at this; linarith
    have h2 : (k : ℝ) * n.choose k = n * (n - 1).choose (k - 1) := by exact_mod_cast h1
    have h3 : q ^ k = q * q ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h3, show n - k = n - 1 - (k - 1) by omega]
    linear_combination q * q ^ (k - 1) * (1 - q) ^ (n - 1 - (k - 1)) * h2
  have e3 : ((n : ℝ) - k + 1) * binP n (k - 1) q = n * (1 - q) * binP (n - 1) (k - 1) q := by
    unfold binP
    have h1 : n.choose (k - 1) * (n - (k - 1)) = n * (n - 1).choose (k - 1) := by
      have := Nat.choose_mul_succ_eq (n - 1) (k - 1)
      rw [show n - 1 + 1 = n by omega] at this; linarith
    have h2 : (n.choose (k - 1) : ℝ) * (n - k + 1) = n * (n - 1).choose (k - 1) := by
      have h4 : ((n - (k - 1) : ℕ) : ℝ) = n - k + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hk]; push_cast; ring
      rw [← h4]; exact_mod_cast h1
    have h3 : (1 - q) ^ (n - (k - 1)) = (1 - q) * (1 - q) ^ (n - 1 - (k - 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [h3]
    linear_combination q ^ (k - 1) * (1 - q) * (1 - q) ^ (n - 1 - (k - 1)) * h2
  have hc : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
  have hn : (n : ℝ) - k + 1 ≠ 0 := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  have hn' : (n : ℝ) - (k - 1) ≠ 0 := by rw [sub_sub_eq_add_sub, add_sub_right_comm]; exact hn
  have e4 : binP n (k - 1) q = n * (1 - q) * binP (n - 1) (k - 1) q / (n - k + 1) := by
    rw [eq_div_iff hn]; linarith
  rw [e1, e4]; unfold gj; rw [hc]
  have e5 : ((k : ℝ) - (k - 1)) / (n - (k - 1)) = 1 / (n - k + 1) := by congr 1 <;> ring
  rw [e5]
  field_simp
  linear_combination ((n : ℝ) - k + 1) * (t - a) * e2

theorem abs_gainφ_diff (ha : 0 ≤ a) (hat : a ≤ t) (ht1 : t ≤ 1) (hk : 1 ≤ k) (j : ℕ) :
    |gainφ k a t (j + 1) - gainφ k a t j| ≤ k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 0 ≤ (k : ℝ) * (t - a) := by nlinarith
  have h3 : (k : ℝ) * (t - a) + a ≤ k := by nlinarith
  unfold gainφ
  rw [abs_le]
  constructor <;> split_ifs <;> first | omega | linarith

/-- The expected leading part moves by at most `nk|q-q'|`. -/
theorem binE_gainφ_lip (ha : 0 ≤ a) (hat : a ≤ t) (ht1 : t ≤ 1) (hk : 1 ≤ k) {q q' : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hq' : q' ∈ Set.Icc (0 : ℝ) 1) :
    |binE n (gainφ k a t) q' - binE n (gainφ k a t) q| ≤ n * k * |q' - q| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := binE n (gainφ k a t))
    (C := n * k) (s := Set.Icc 0 1) (fun x _ => (hasDerivAt_binE n (gainφ k a t) x).hasDerivWithinAt)
    (fun x hx => ?_) (convex_Icc 0 1) hq hq'
  · simpa [Real.norm_eq_abs] using this
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    rw [abs_le]
    constructor
    · have := binE_mono (m := n - 1) (f := fun _ => -(k : ℝ)) (g := fun j => gainφ k a t (j + 1) - gainφ k a t j)
        (fun j _ => (abs_le.1 (abs_gainφ_diff ha hat ht1 hk j)).1) hx.1 hx.2
      rwa [binE_const] at this
    · have := binE_mono (m := n - 1) (g := fun _ => (k : ℝ)) (f := fun j => gainφ k a t (j + 1) - gainφ k a t j)
        (fun j _ => (abs_le.1 (abs_gainφ_diff ha hat ht1 hk j)).2) hx.1 hx.2
      rwa [binE_const] at this

/-- **Appendix D.2, first case.** When the two tail conditions hold, the expected gain is at least its
value at `F_{p,s}` minus `k(1+4n)ε`. -/
theorem gain_lower (ha : 0 ≤ a) (hb : b ≤ 1) (hk : 1 ≤ k) (hkn : k < n) (htb : t ≤ b) {ε : ℝ} (hε : 0 < ε)
    (hεt : ε < t - a) (hp : p ∈ Set.Icc (0 : ℝ) 1) {F : Measure ℝ} (hF : IsLaw a b F)
    (h1 : tail F (a + ε) ≤ p + ε) (h2 : p - ε ≤ wtail F t) :
    n * binP (n - 1) (k - 1) p * (p * t - a * gj n k (k - 1) p) - k * (1 + 4 * n) * ε ≤
      ∫ v, gainR k t v ∂(iid n F) := by
  haveI := hF.prob
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hzy : wtail F t ≤ tail F (a + ε) :=
    measureReal_mono fun x (hx : t ≤ x) => show a + ε < x by linarith
  set z := wtail F t
  set y := tail F (a + ε)
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := wtail_mem F t
  -- pointwise bound
  have hpt : ∀ v ∈ box n a b, gainφ k a t (cnt (Ici t) v) - k * ε -
      k * ((cnt (Ioi (a + ε)) v : ℝ) - cnt (Ici t) v) ≤ gainR k t v := by
    intro v hv
    have hw0 : ordStat v (k + 1) ∈ Set.Icc a b := ordStat_mem_Icc hv (by omega) (by omega)
    have hNN : cnt (Ici t) v ≤ cnt (Ioi (a + ε)) v :=
      cnt_mono (fun x (hx : t ≤ x) => show a + ε < x by linarith) v
    have hw : cnt (Ioi (a + ε)) v ≤ k → ordStat v (k + 1) ≤ a + ε := fun h => by
      by_contra hcon; push Not at hcon
      have := (lt_ordStat_iff v (by omega) (by omega) (a + ε)).1 hcon; omega
    have hD : (0 : ℝ) ≤ (cnt (Ioi (a + ε)) v : ℝ) - cnt (Ici t) v := by
      rw [sub_nonneg]; exact_mod_cast hNN
    have hD1 : cnt (Ici t) v < cnt (Ioi (a + ε)) v → (1 : ℝ) ≤ (cnt (Ioi (a + ε)) v : ℝ) - cnt (Ici t) v :=
      fun h => by
        have : ((cnt (Ici t) v + 1 : ℕ) : ℝ) ≤ cnt (Ioi (a + ε)) v := by exact_mod_cast h
        push_cast at this; linarith
    have hkD := mul_nonneg (by linarith : (0 : ℝ) ≤ k) hD
    have hkε : 0 ≤ (k : ℝ) * ε := by positivity
    unfold gainR gainφ
    by_cases c1 : cnt (Ici t) v = k
    · rw [if_pos c1, if_neg (by omega), if_pos c1, if_neg (by omega)]
      rcases hNN.eq_or_lt with e | e
      · have := hw (by omega)
        nlinarith
      · have := hD1 e
        have hwt : ordStat v (k + 1) < t := by
          by_contra hcon; push Not at hcon
          have := (le_ordStat_iff v (by omega) (by omega) t).1 hcon; omega
        nlinarith
    · rw [if_neg c1, if_neg c1]
      by_cases c2 : cnt (Ici t) v = k - 1
      · rw [if_pos c2, if_pos c2]
        rcases hNN.eq_or_lt with e | e
        · have := hw (by omega)
          nlinarith
        · have := hD1 e
          nlinarith [hw0.2]
      · rw [if_neg c2, if_neg c2]; linarith
  have i1 := integrable_comp_cnt (n := n) F (S := Ici t) measurableSet_Ici (gainφ k a t)
  have i2 := integrable_comp_cnt (n := n) F (S := Ioi (a + ε)) measurableSet_Ioi (fun j => (j : ℝ))
  have i3 := integrable_comp_cnt (n := n) F (S := Ici t) measurableSet_Ici (fun j => (j : ℝ))
  have hid : ∀ x, binE n (fun j => (j : ℝ)) x = n * x := fun x => by
    have := binE_id_mul n (fun _ => 1) x
    simpa [binE_const] using this
  have hint := integral_mono_ae ((i1.sub (integrable_const ((k : ℝ) * ε))).sub ((i2.sub i3).const_mul (k : ℝ)))
    (integrable_gainR (t := t) ha hb hk hkn htb hF) (hF.ae_box.mono hpt)
  have e : ∫ v, (gainφ k a t (cnt (Ici t) v) - (k : ℝ) * ε -
      (k : ℝ) * ((cnt (Ioi (a + ε)) v : ℝ) - (cnt (Ici t) v : ℝ))) ∂(iid n F) =
      binE n (gainφ k a t) z - k * ε - k * (n * y - n * z) := by
    have j1 : Integrable (fun v => gainφ k a t (cnt (Ici t) v) - (k : ℝ) * ε) (iid n F) :=
      i1.sub (integrable_const _)
    have j2 : Integrable (fun v => (k : ℝ) * ((cnt (Ioi (a + ε)) v : ℝ) - (cnt (Ici t) v : ℝ))) (iid n F) :=
      (i2.sub i3).const_mul _
    rw [integral_sub j1 j2, integral_sub i1 (integrable_const _), integral_const_mul,
      integral_const_mul (k : ℝ) (fun v => (cnt (Ioi (a + ε)) v : ℝ) - (cnt (Ici t) v : ℝ)), integral_sub i2 i3,
      integral_cnt F measurableSet_Ici, integral_cnt F measurableSet_Ioi (fun j => (j : ℝ)),
      integral_cnt F measurableSet_Ici (fun j => (j : ℝ)), hid, hid]
    simp [z, y, wtail, tail]
  replace hint := e.symm.trans_le hint
  have hlip := binE_gainφ_lip (n := n) ha (by linarith : a ≤ t) (htb.trans hb) hk hp hz
  have hzp : |z - p| ≤ ε := by rw [abs_le]; constructor <;> linarith
  have h3 := (abs_le.1 hlip).1
  rw [binE_gainφ hk hkn p] at h3
  have hnk : (0 : ℝ) ≤ n * k := by positivity
  have h4 := mul_le_mul_of_nonneg_left hzp hnk
  have h5 : (n : ℝ) * k * (y - z) ≤ n * k * (2 * ε) := mul_le_mul_of_nonneg_left (by linarith) hnk
  have h6 : 0 ≤ (n : ℝ) * k * ε := by positivity
  nlinarith

end RMUA
