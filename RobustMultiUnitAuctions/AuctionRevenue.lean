import RobustMultiUnitAuctions.Auction

/-!
# Realized and priority-averaged revenue of the two auctions: (A-3)
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a b s : ℝ}

open scoped Classical in
/-- With report below the threshold, `i` would get one of the remaining slots by lottery. -/
def lowWins (k : ℕ) (s : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  cntOn (Finset.univ.erase i) (Ici s) v + #{j | j ≠ i ∧ v j < s ∧ π j < π i} < k

theorem poolWins_update_low {π : Equiv.Perm (Fin n)} {v : Fin n → ℝ} {i : Fin n} {t : ℝ}
    (ht : t < s) : poolWins k s π (Function.update v i t) i ↔ lowWins k s π v i := by
  classical
  unfold poolWins vickWins lowWins
  simp only [Function.update_self, not_le.2 ht, false_and, ht, true_and, false_or]
  have e1 : ({j | s ≤ Function.update v i t j} : Finset (Fin n)) =
      {j ∈ Finset.univ.erase i | v j ∈ Ici s} := by
    ext j; by_cases h : j = i
    · subst h; simp [ht]
    · simp [h]
  have e2 : ({j | Function.update v i t j < s ∧ π j < π i} : Finset (Fin n)) =
      ({j | j ≠ i ∧ v j < s ∧ π j < π i} : Finset (Fin n)) := by
    ext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [e1, e2]; rfl

open scoped Classical in
theorem card_beats_update_le (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    #{j | s ≤ Function.update v i t j ∧ beats (Function.update v i t) π j i} ≤
      cntOn (Finset.univ.erase i) (Ici s) v := by
  classical
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase] at hj ⊢
  have hji : j ≠ i := by rintro rfl; exact absurd hj.2 (beats_irrefl _ _ _)
  rw [Function.update_of_ne hji] at hj
  exact ⟨hji, hj.1⟩

open scoped Classical in
/-- The critical payment in `Pool(s)`: `max{s,v^{(k+1)}}` if at least `k` rivals are high; otherwise
the floor `a` if priority would suffice after a low report, and `s` if not. -/
theorem pool_critPrice (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ box n a b) {i : Fin n}
    (hw : poolWins k s π v i) :
    sInf {t | t ∈ Set.Icc a b ∧ poolWins k s π (Function.update v i t) i} =
      if k ≤ cntOn (Finset.univ.erase i) (Ici s) v then max s (ordStat v (k + 1))
      else if lowWins k s π v i then a else s := by
  have hab : a ≤ b := hs.1.trans hs.2
  split_ifs with h1 h2
  · have hl : ¬ lowWins k s π v i := by unfold lowWins; omega
    have e : ∀ t, poolWins k s π (Function.update v i t) i ↔
        vickWins k s π (Function.update v i t) i := by
      intro t
      rcases lt_or_ge t s with ht | ht
      · rw [poolWins_update_low ht]
        simp only [hl, false_iff]
        unfold vickWins; simp [not_le.2 ht]
      · unfold poolWins; simp [not_lt.2 ht]
    simp_rw [e]
    have := (e (v i)).1 (by rwa [Function.update_eq_self])
    rw [Function.update_eq_self] at this
    exact vick_critPrice ha hs hkn π hv this
  · have e : ∀ t, poolWins k s π (Function.update v i t) i := by
      intro t
      rcases lt_or_ge t s with ht | ht
      · rwa [poolWins_update_low ht]
      · left; refine ⟨by simpa using ht, (card_beats_update_le π v i t).trans_lt (not_le.1 h1)⟩
    simp only [e, and_true]
    exact csInf_Icc hab
  · have e : ∀ t, poolWins k s π (Function.update v i t) i ↔ s ≤ t := by
      intro t
      rcases lt_or_ge t s with ht | ht
      · rw [poolWins_update_low ht]; simp [h2, not_le.2 ht]
      · simp only [ht, iff_true]
        left; refine ⟨by simpa using ht, (card_beats_update_le π v i t).trans_lt (not_le.1 h1)⟩
    have : {t | t ∈ Set.Icc a b ∧ poolWins k s π (Function.update v i t) i} = Set.Icc s b := by
      ext t; simp only [Set.mem_setOf_eq, e, Set.mem_Icc]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h', h.2⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨hs.1.trans h, h'⟩, h⟩
    rw [this, csInf_Icc hs.2]

/-- `k (v^{(k+1)}-s)_+` as an integral over price levels. -/
theorem excess_eq (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hkn : k ≤ n) {v : Fin n → ℝ}
    (hv : v ∈ box n a b) : (k : ℝ) * max (ordStat v (k + 1) - s) 0 =
      ∫ t in s..b, (k : ℝ) * (if k < cnt (Ioi t) v then 1 else 0) := by
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rcases hkn.eq_or_lt with h | h
  · rw [ordStat_of_gt v (by omega), max_eq_right (by linarith [hs.1])]
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t _
      have := cnt_le (Ioi t) v
      beta_reduce; rw [if_neg (by omega)]
  · rw [← integral_indicator_lt hs.2 (ordStat_mem_Icc hv (by omega) (by omega)).2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [lt_ordStat_iff v (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ n) t]
    rfl

/-- Realized revenue of `Vick(s)`, for every priority order and including all ties. -/
theorem vick_revenue (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ box n a b) :
    ∑ i, critPay a b (vickWins k s π) v i =
      s * ((min (cnt (Ici s) v) k : ℕ) : ℝ) + k * max (ordStat v (k + 1) - s) 0 := by
  classical
  have h1 : ∀ i, critPay a b (vickWins k s π) v i =
      if vickWins k s π v i then max s (ordStat v (k + 1)) else 0 := by
    intro i; unfold critPay
    split_ifs with h
    · exact vick_critPrice ha hs hkn π hv h
    · rfl
  have h2 : (#{i | vickWins k s π v i} : ℕ) = min (cnt (Ici s) v) k := by
    rw [← ncard_vickWins π v, ← Set.ncard_coe_finset]; simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h2]
  rcases le_or_gt (ordStat v (k + 1)) s with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · have hk' : k < n := by
      by_contra hcon
      rw [ordStat_of_gt v (by omega)] at h; linarith [hs.1]
    have h3 : k + 1 ≤ cnt (Ici s) v :=
      (le_ordStat_iff v (by omega) (by omega) s).1 h.le
    rw [max_eq_right h.le, max_eq_left (by linarith), min_eq_right (by omega)]; ring

/-- The premium factor `b_j` in (A-3). -/
noncomputable def bfun (n k : ℕ) (j : ℕ) : ℝ :=
  if j ≤ k then (j : ℝ) * ((n : ℝ) - k) / ((n : ℝ) - j + 1) else k

/-! ### Averaging over the priority order -/

open scoped Classical in
/-- Among `T ∪ {i}` the priority rank of `i` is uniform. -/
theorem sum_perm_rank (T : Finset (Fin n)) {i : Fin n} (hi : i ∉ T) {m : ℕ} (hm : m ≤ #T + 1) :
    ∑ π : Equiv.Perm (Fin n), (if #{l ∈ T | π l < π i} < m then (1 : ℝ) else 0) =
      (n.factorial : ℝ) * (m / (#T + 1)) := by
  set S := insert i T
  have hS : #S = #T + 1 := Finset.card_insert_of_notMem hi
  let c : Fin n → ℝ := fun i' =>
    ∑ π : Equiv.Perm (Fin n), (if #{l ∈ S | π l < π i'} < m then (1 : ℝ) else 0)
  have h0 : ∑ π : Equiv.Perm (Fin n), (if #{l ∈ T | π l < π i} < m then (1 : ℝ) else 0) = c i := by
    refine Finset.sum_congr rfl fun π _ => ?_
    have : ({l ∈ S | π l < π i} : Finset _) = {l ∈ T | π l < π i} := by
      ext l; simp only [S, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 (lt_irrefl _)
        · exact ⟨h, h2⟩
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
    rw [this]
  have hc : ∀ i' ∈ S, c i' = c i := by
    intro i' hi'
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i i')) _ _ fun π => ?_
    have : #{l ∈ S | π l < π i'} = #{l ∈ S | (π * Equiv.swap i i') l < (π * Equiv.swap i i') i} := by
      refine Finset.card_bij (fun l _ => Equiv.swap i i' l) ?_ ?_ ?_
      · intro l hl
        rw [Finset.mem_filter] at hl ⊢
        refine ⟨?_, by simpa using hl.2⟩
        by_cases h1 : l = i
        · subst h1; simpa using hi'
        · by_cases h2 : l = i'
          · subst h2; simp [S]
          · beta_reduce; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hl.1
      · intro l _ l' _ h; exact (Equiv.swap i i').injective h
      · intro l hl
        rw [Finset.mem_filter] at hl
        refine ⟨Equiv.swap i i' l, ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨?_, by simpa using hl.2⟩
        by_cases h1 : l = i
        · subst h1; simpa using hi'
        · by_cases h2 : l = i'
          · subst h2; simp [S]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hl.1
    simp only [this, Equiv.coe_mulRight]
    congr
  have h1 : ∑ i' ∈ S, c i' = (n.factorial : ℝ) * m := by
    simp only [c]
    rw [Finset.sum_comm]
    have : ∀ π : Equiv.Perm (Fin n), ∑ i' ∈ S, (if #{l ∈ S | π l < π i'} < m then (1 : ℝ) else 0) = m := by
      intro π
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h3 := card_rank_lt S (fun l i' => π l < π i') (fun _ => lt_irrefl _)
          (fun _ _ _ _ _ _ h h' => h.trans h')
          (fun _ _ _ _ h => lt_or_gt_of_ne (π.injective.ne h)) m
      rw [min_eq_left (by omega)] at h3
      norm_cast
      convert h3
    rw [Finset.sum_congr rfl fun π _ => this π]
    simp [Finset.card_univ, Fintype.card_perm]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hS] at h1
  rw [h0]
  have : ((#T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at h1 this ⊢
  field_simp; linarith

/-- Priority-averaged revenue of `Pool(s)`, including all ties. -/
theorem pool_revenue (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hkn : k ≤ n) {v : Fin n → ℝ}
    (hv : v ∈ box n a b) :
    (∑ π : Equiv.Perm (Fin n), ∑ i, critPay a b (poolWins k s π) v i) / n.factorial =
      k * a + (s - a) * bfun n k (cnt (Ici s) v) + k * max (ordStat v (k + 1) - s) 0 := by
  classical
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have h1 : ∀ π i, critPay a b (poolWins k s π) v i = if poolWins k s π v i then
      (if k ≤ cntOn (Finset.univ.erase i) (Ici s) v then max s (ordStat v (k + 1))
        else if lowWins k s π v i then a else s) else 0 := by
    intro π i; unfold critPay
    split_ifs with h <;> first | rfl | skip
    all_goals
      have := pool_critPrice ha hs hkn π hv h
      simp_all
  set j := cnt (Ici s) v with hj
  rcases lt_or_ge k j with hkj | hkj
  · -- more than `k` high bids: the highest losing bid sets all prices
    have h2 : ∀ π : Equiv.Perm (Fin n), ∑ i, critPay a b (poolWins k s π) v i =
        k * max s (ordStat v (k + 1)) := by
      intro π
      have h3 : ∀ i, critPay a b (poolWins k s π) v i =
          if poolWins k s π v i then max s (ordStat v (k + 1)) else 0 := by
        intro i; rw [h1]
        have h4 := cntOn_erase (Ici s) v i
        have h5 : k ≤ cntOn (Finset.univ.erase i) (Ici s) v := by
          rw [← hj] at h4; split_ifs at h4 <;> omega
        rw [if_pos h5]
      rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      have := ncard_poolWins (k := k) (s := s) π v
      rw [min_eq_left hkn] at this
      rw [← Set.ncard_coe_finset]; simpa using this
    rw [Finset.sum_congr rfl fun π _ => h2 π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hfac]
    unfold bfun; rw [if_neg (by omega)]
    have h3 : s ≤ ordStat v (k + 1) :=
      (le_ordStat_iff v (by omega) (hkj.trans_le (cnt_le _ _)) s).2 hkj
    rw [max_eq_right h3, max_eq_left (by linarith)]; ring
  · -- at most `k` high bids
    have hjn : j ≤ n := cnt_le _ _
    have hord : max (ordStat v (k + 1) - s) 0 = 0 := by
      refine max_eq_right ?_
      rcases hkn.eq_or_lt with h | h
      · rw [ordStat_of_gt v (by omega)]; linarith [hs.1]
      · by_contra hcon
        have := (le_ordStat_iff v (by omega) (by omega : k + 1 ≤ n) s).1 (by linarith)
        omega
    rw [hord, mul_zero, add_zero]
    let Hi : Finset (Fin n) := {i | s ≤ v i}
    let Lo : Finset (Fin n) := {i | v i < s}
    have hHi : #Hi = j := rfl
    have hLo : #Lo = n - j := by
      have : #Hi + #Lo = n := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun i => s ≤ v i)
        simpa [Hi, Lo, not_le] using this
      omega
    have hhigh : ∀ π, ∀ i ∈ Hi, critPay a b (poolWins k s π) v i =
        s - (s - a) * (if #{l ∈ Lo | π l < π i} < k - (j - 1) then (1 : ℝ) else 0) := by
      intro π i hi
      have hi' : s ≤ v i := by simpa [Hi] using hi
      have h4 := cntOn_erase (Ici s) v i
      rw [if_pos (show v i ∈ Ici s from hi')] at h4
      have h5 : ¬ k ≤ cntOn (Finset.univ.erase i) (Ici s) v := by omega
      have hw : poolWins k s π v i := by
        left; refine ⟨hi', ?_⟩
        have := card_beats_update_le (s := s) π v i (v i)
        simp only [Function.update_eq_self] at this
        refine lt_of_le_of_lt ?_ (not_le.1 h5)
        convert this
      have h6 : lowWins k s π v i ↔ #{l ∈ Lo | π l < π i} < k - (j - 1) := by
        unfold lowWins
        have : ({l | l ≠ i ∧ v l < s ∧ π l < π i} : Finset (Fin n)) = {l ∈ Lo | π l < π i} := by
          ext l; simp only [Lo, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; exact ⟨by rintro rfl; linarith [h.1], h⟩
        rw [this]; omega
      rw [h1, if_pos hw, if_neg h5]
      by_cases h7 : lowWins k s π v i
      · rw [if_pos h7, if_pos (h6.1 h7)]; ring
      · rw [if_neg h7, if_neg (fun h => h7 (h6.2 h))]; ring
    have hlow : ∀ π, ∑ i ∈ Lo, critPay a b (poolWins k s π) v i = a * ((k : ℝ) - j) := by
      intro π
      have h3 : ∀ i ∈ Lo, critPay a b (poolWins k s π) v i =
          if poolWins k s π v i then a else 0 := by
        intro i hi
        have hi' : v i < s := by simpa [Lo] using hi
        rw [h1]
        split_ifs with h h5 h6
        · rw [← Function.update_eq_self i v, poolWins_update_low hi'] at h
          unfold lowWins at h; omega
        · rfl
        · rw [← Function.update_eq_self i v, poolWins_update_low hi'] at h
          exact absurd h h6
        · rfl
      rw [Finset.sum_congr rfl h3, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h7 := ncard_poolWins (k := k) (s := s) π v
      rw [min_eq_left hkn] at h7
      have h8 : ({i | poolWins k s π v i} : Set (Fin n)) =
          ((Hi ∪ Lo.filter (fun i => poolWins k s π v i) : Finset (Fin n)) : Set (Fin n)) := by
        ext i
        simp only [Set.mem_setOf_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe,
          Finset.mem_filter]
        constructor
        · intro h
          rcases le_or_gt s (v i) with h9 | h9
          · left; simpa [Hi] using h9
          · right; exact ⟨by simpa [Lo] using h9, h⟩
        · rintro (h | h)
          · have hi' : s ≤ v i := by simpa [Hi] using h
            left; refine ⟨hi', ?_⟩
            have h4 := cntOn_erase (Ici s) v i
            rw [if_pos (show v i ∈ Ici s from hi')] at h4
            have := card_beats_update_le (s := s) π v i (v i)
            simp only [Function.update_eq_self] at this
            refine lt_of_le_of_lt ?_ (show cntOn (Finset.univ.erase i) (Ici s) v < k by omega)
            convert this
          · exact h.2
      rw [h8, Set.ncard_coe_finset, Finset.card_union_of_disjoint, hHi] at h7
      · have : (k : ℝ) = j + #(Lo.filter (fun i => poolWins k s π v i)) := by exact_mod_cast h7.symm
        rw [this]; ring
      · refine Finset.disjoint_left.2 fun i h9 h10 => ?_
        simp only [Hi, Lo, Finset.mem_filter, Finset.mem_univ, true_and] at h9 h10
        linarith [h10.1]
    have hsplit : ∀ f : Fin n → ℝ, ∑ i, f i = ∑ i ∈ Hi, f i + ∑ i ∈ Lo, f i := by
      intro f
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i => s ≤ v i) f
      simp only [not_le] at this
      exact this.symm
    have h3 : ∀ π : Equiv.Perm (Fin n), ∑ i, critPay a b (poolWins k s π) v i =
        ∑ i ∈ Hi, (s - (s - a) * (if #{l ∈ Lo | π l < π i} < k - (j - 1) then (1 : ℝ) else 0))
          + a * ((k : ℝ) - j) := by
      intro π; rw [hsplit, hlow, Finset.sum_congr rfl (hhigh π)]
    rw [Finset.sum_congr rfl fun π _ => h3 π, Finset.sum_add_distrib, Finset.sum_comm]
    have h4 : ∀ i ∈ Hi, ∑ π : Equiv.Perm (Fin n),
        (s - (s - a) * (if #{l ∈ Lo | π l < π i} < k - (j - 1) then (1 : ℝ) else 0)) =
        n.factorial * (s - (s - a) * (((k - (j - 1) : ℕ) : ℝ) / ((n : ℝ) - j + 1))) := by
      intro i hi
      have hi0 : i ∉ Lo := by
        have : s ≤ v i := by simpa [Hi] using hi
        simp [Lo, this]
      have hj1 : 1 ≤ j := by rw [← hHi]; exact Finset.card_pos.2 ⟨i, hi⟩
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_perm_rank Lo hi0 (by omega), hLo,
        Nat.cast_sub hjn]
      simp [Finset.card_univ, Fintype.card_perm]; ring
    rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hHi]
    unfold bfun; rw [if_pos hkj]
    have hden : (n : ℝ) - j + 1 ≠ 0 := by
      have : (j : ℝ) ≤ n := by exact_mod_cast hjn
      linarith
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; simp; field_simp
    · have : ((k - (j - 1) : ℕ) : ℝ) = k - j + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub h0]; push_cast; ring
      rw [this]; field_simp; ring

end RMUA
