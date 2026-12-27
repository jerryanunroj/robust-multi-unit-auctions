import RobustMultiUnitAuctions.CriticalPrice

/-!
# The Vickrey and pooling auctions (Definition 2)

`π i` is the position of buyer `i` in the priority order (smaller is better).
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a b s : ℝ}

/-- `j` is ranked above `i` by bid, with ties resolved by priority. -/
def beats (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (j i : Fin n) : Prop :=
  v i < v j ∨ (v j = v i ∧ π j < π i)

open scoped Classical in
/-- `Vick(s)`: serve the `k` highest bids among those that are at least `s`. -/
def vickWins (k : ℕ) (s : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  s ≤ v i ∧ #{j | s ≤ v j ∧ beats v π j i} < k

open scoped Classical in
/-- `Pool(s)`: serve the `k` highest bids among those that are at least `s`, and fill the remaining
slots from the bidders below `s` in priority order, ignoring their bids. -/
def poolWins (k : ℕ) (s : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  vickWins k s π v i ∨ (v i < s ∧ #{j | s ≤ v j} + #{j | v j < s ∧ π j < π i} < k)

theorem beats_irrefl (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) : ¬ beats v π i i := by
  simp [beats]

theorem beats_trans {v : Fin n → ℝ} {π : Equiv.Perm (Fin n)} {i j l : Fin n}
    (h1 : beats v π i j) (h2 : beats v π j l) : beats v π i l := by
  unfold beats at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right; exact ⟨h1.trans h2, h1'.trans h2'⟩

theorem beats_total (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j) :
    beats v π i j ∨ beats v π j i := by
  unfold beats
  rcases lt_trichotomy (v i) (v j) with h1 | h1 | h1
  · right; left; exact h1
  · rcases lt_trichotomy (π i) (π j) with h2 | h2 | h2
    · left; right; exact ⟨h1, h2⟩
    · exact absurd (π.injective h2) h
    · right; right; exact ⟨h1.symm, h2⟩
  · left; left; exact h1

open scoped Classical in
/-- In a strictly ordered finite set `S`, exactly `min m |S|` elements have fewer than `m`
predecessors. -/
theorem card_rank_lt (S : Finset (Fin n)) (r : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ r i i)
    (htr : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, r i j → r j l → r i l)
    (htot : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i j ∨ r j i) (m : ℕ) :
    #{i ∈ S | #{j ∈ S | r j i} < m} = min m #S := by
  set ρ : Fin n → ℕ := fun i => #{j ∈ S | r j i}
  have hlt : ∀ i ∈ S, ∀ j ∈ S, r i j → ρ i < ρ j := by
    intro i hi j hj h
    refine Finset.card_lt_card ⟨fun l hl => ?_, fun hcon => ?_⟩
    · rw [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, htr l hl.1 i hi j hj hl.2 h⟩
    · have : i ∈ ({l ∈ S | r l i} : Finset _) := hcon (by rw [Finset.mem_filter]; exact ⟨hi, h⟩)
      rw [Finset.mem_filter] at this; exact hirr i this.2
  have hinj : Set.InjOn ρ S := by
    intro i hi j hj h
    by_contra hne
    rcases htot i hi j hj hne with h1 | h1
    · exact (hlt i hi j hj h1).ne h
    · exact (hlt j hj i hi h1).ne h.symm
  have himg : S.image ρ = Finset.range #S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_range]
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hcon => ?_⟩
      have := hcon hi
      rw [Finset.mem_filter] at this; exact hirr i this.2
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have h1 : #{i ∈ S | ρ i < m} = #((S.image ρ).filter (· < m)) := by
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    exact hinj.mono (fun x hx => (Finset.mem_filter.1 hx).1)
  rw [h1, himg]
  have : (Finset.range #S).filter (· < m) = Finset.range (min m #S) := by ext x; simp; omega
  rw [this, Finset.card_range]

open scoped Classical in
theorem vickWins_iff (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    vickWins k s π v i ↔ i ∈ ({i ∈ ({i | s ≤ v i} : Finset (Fin n)) |
      #{j ∈ ({i | s ≤ v i} : Finset (Fin n)) | beats v π j i} < k} : Finset (Fin n)) := by
  simp [vickWins, Finset.filter_filter]

/-- The number of buyers served by `Vick(s)`. -/
theorem ncard_vickWins (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    {i | vickWins k s π v i}.ncard = min (cnt (Ici s) v) k := by
  classical
  have := card_rank_lt ({i | s ≤ v i} : Finset (Fin n)) (beats v π) (beats_irrefl v π)
    (fun _ _ _ _ _ _ => beats_trans) (fun _ _ _ _ h => beats_total v π h) k
  rw [min_comm] at this
  rw [show {i | vickWins k s π v i} = (({i ∈ ({i | s ≤ v i} : Finset (Fin n)) |
      #{j ∈ ({i | s ≤ v i} : Finset (Fin n)) | beats v π j i} < k} : Finset (Fin n)) :
      Set (Fin n)) from by ext i; exact vickWins_iff π v i, Set.ncard_coe_finset, this]
  rfl

/-- The ranking used by `Pool(s)`: high bids first, by bid and priority, then low bids by
priority. -/
def pbeats (s : ℝ) (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (j i : Fin n) : Prop :=
  (s ≤ v j ∧ v i < s) ∨ (s ≤ v j ∧ s ≤ v i ∧ beats v π j i) ∨ (v j < s ∧ v i < s ∧ π j < π i)

open scoped Classical in
theorem poolWins_iff (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    poolWins k s π v i ↔ #{j | pbeats s v π j i} < k := by
  unfold poolWins vickWins
  by_cases h : s ≤ v i
  · simp only [h, true_and, not_lt.2 h, false_and, or_false]
    have : ∀ j, pbeats s v π j i ↔ s ≤ v j ∧ beats v π j i := by
      intro j; simp [pbeats, h, not_lt.2 h]
    simp_rw [this]
  · have h' := not_le.1 h
    simp only [h, false_and, h', true_and, false_or]
    have : ({j | pbeats s v π j i} : Finset (Fin n)) =
        ({j | s ≤ v j} : Finset (Fin n)) ∪ ({j | v j < s ∧ π j < π i} : Finset (Fin n)) := by
      ext j; simp [pbeats, h, h']
    rw [this, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; linarith [h2.1]

/-- `Pool(s)` serves `min n k` buyers. -/
theorem ncard_poolWins (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    {i | poolWins k s π v i}.ncard = min k n := by
  classical
  have := card_rank_lt (Finset.univ : Finset (Fin n)) (pbeats s v π)
    (fun i => by simp [pbeats, beats_irrefl])
    (fun i _ j _ l _ h1 h2 => by
      unfold pbeats at *
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact absurd h1.2 (not_lt.2 h2.1)
      · exact absurd h1.2 (not_lt.2 h2.1)
      · exact Or.inl ⟨h1.1, h2.2.1⟩
      · exact Or.inl ⟨h1.1, h2.2⟩
      · exact Or.inr (Or.inl ⟨h1.1, h2.2.1, beats_trans h1.2.2 h2.2.2⟩)
      · exact absurd h1.2.1 (not_le.2 h2.1)
      · exact absurd h1.2.1 (not_lt.2 h2.1)
      · exact absurd h1.2.1 (not_lt.2 h2.1)
      · exact Or.inr (Or.inr ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩))
    (fun i _ j _ h => by
      unfold pbeats
      rcases le_or_gt s (v i) with h1 | h1 <;> rcases le_or_gt s (v j) with h2 | h2
      · rcases beats_total v π h with h3 | h3
        · left; right; left; exact ⟨h1, h2, h3⟩
        · right; right; left; exact ⟨h2, h1, h3⟩
      · left; left; exact ⟨h1, h2⟩
      · right; left; exact ⟨h2, h1⟩
      · rcases lt_trichotomy (π i) (π j) with h3 | h3 | h3
        · left; right; right; exact ⟨h1, h2, h3⟩
        · exact absurd (π.injective h3) h
        · right; right; right; exact ⟨h2, h1, h3⟩) k
  rw [show {i | poolWins k s π v i} = ((({i | #{j | pbeats s v π j i} < k} : Finset (Fin n))) :
      Set (Fin n)) from by ext i; simp [poolWins_iff], Set.ncard_coe_finset, this]
  simp

/-! ### Monotonicity in own report -/

open scoped Classical in
theorem beats_update_card_le (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) {r t : ℝ}
    (hrt : r ≤ t) :
    #{j | s ≤ Function.update v i t j ∧ beats (Function.update v i t) π j i} ≤
      #{j | s ≤ Function.update v i r j ∧ beats (Function.update v i r) π j i} := by
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_cases h : j = i
  · subst h; exact absurd hj.2 (beats_irrefl _ _ _)
  · unfold beats at *
    simp only [Function.update_of_ne h, Function.update_self] at hj ⊢
    refine ⟨hj.1, ?_⟩
    rcases hj.2 with h1 | ⟨h1, h2⟩
    · left; linarith
    · rcases hrt.eq_or_lt with h3 | h3
      · right; exact ⟨h1.trans h3.symm, h2⟩
      · left; linarith

theorem monoRule_vick (π : Equiv.Perm (Fin n)) : MonoRule a b (vickWins k s π) := by
  classical
  intro v i r _ t _ hrt hw
  unfold vickWins at *
  simp only [Function.update_self] at *
  exact ⟨hw.1.trans hrt, (beats_update_card_le π v i hrt).trans_lt hw.2⟩

theorem monoRule_pool (π : Equiv.Perm (Fin n)) : MonoRule a b (poolWins k s π) := by
  classical
  intro v i r hr t ht hrt hw
  rcases hw with hw | ⟨hw1, hw2⟩
  · exact Or.inl (monoRule_vick π v i r hr t ht hrt hw)
  · simp only [Function.update_self] at hw1
    by_cases hts : s ≤ t
    · left
      refine ⟨by simpa using hts, lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_)
        ((Nat.le_add_right _ _).trans_lt hw2)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases h : j = i
      · subst h; exact absurd hj.2 (beats_irrefl _ _ _)
      · simpa [Function.update_of_ne h] using hj.1
    · right
      refine ⟨by simpa using not_le.1 hts, lt_of_le_of_lt (le_of_eq ?_) hw2⟩
      congr 2
      · ext j; by_cases h : j = i
        · subst h; simp [hts, not_le.2 hw1]
        · simp [Function.update_of_ne h]
      · ext j; by_cases h : j = i
        · subst h; simp
        · simp [Function.update_of_ne h]

/-! ### Critical payments -/

theorem cnt_update_le {S : Set ℝ} (v : Fin n → ℝ) (i : Fin n) (hi : v i ∈ S) :
    ∀ t, cnt S (Function.update v i t) ≤ cnt S v := by
  classical
  intro t
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_cases h : j = i
  · subst h; exact hi
  · simpa [Function.update_of_ne h] using hj

open scoped Classical in
/-- Rivals of `i` in `S`. -/
theorem cntOn_erase (S : Set ℝ) (v : Fin n → ℝ) (i : Fin n) :
    cnt S v = cntOn (Finset.univ.erase i) S v + if v i ∈ S then 1 else 0 := by
  unfold cnt cntOn
  rw [← Finset.insert_erase (Finset.mem_univ i), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; simp
  · simp

theorem cntOn_erase_update (S : Set ℝ) (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    cntOn (Finset.univ.erase i) S (Function.update v i t) = cntOn (Finset.univ.erase i) S v := by
  classical
  unfold cntOn
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The critical payment in `Vick(s)` is `max{s, v^{(k+1)}}`. -/
theorem vick_critPrice (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ box n a b) {i : Fin n}
    (hw : vickWins k s π v i) :
    sInf {t | t ∈ Set.Icc a b ∧ vickWins k s π (Function.update v i t) i} =
      max s (ordStat v (k + 1)) := by
  classical
  have hlow : ∀ t, vickWins k s π (Function.update v i t) i → max s (ordStat v (k + 1)) ≤ t := by
    intro t ht
    unfold vickWins at ht
    simp only [Function.update_self] at ht
    refine max_le ht.1 ?_
    by_contra hcon
    push Not at hcon
    rcases hkn.eq_or_lt with h | h
    · rw [ordStat_of_gt v (by omega)] at hcon; linarith [ht.1, hs.1]
    · rw [lt_ordStat_iff v (by omega) (by omega)] at hcon
      rw [cntOn_erase _ v i] at hcon
      have h1 : k ≤ cntOn (Finset.univ.erase i) (Ioi t) v := by split_ifs at hcon <;> omega
      refine absurd ht.2 (not_lt.2 (h1.trans (Finset.card_le_card fun j hj => ?_)))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
        Set.mem_Ioi] at hj ⊢
      rw [Function.update_of_ne hj.1]
      refine ⟨ht.1.trans hj.2.le, Or.inl ?_⟩
      rw [Function.update_self, Function.update_of_ne hj.1]; exact hj.2
  have hvi : max s (ordStat v (k + 1)) ≤ v i := hlow (v i) (by rwa [Function.update_eq_self])
  have hmem : v i ∈ {t | t ∈ Set.Icc a b ∧ vickWins k s π (Function.update v i t) i} :=
    ⟨hv i, by rwa [Function.update_eq_self]⟩
  refine le_antisymm ?_ (le_csInf ⟨_, hmem⟩ fun t ht => hlow t ht.2)
  rcases hvi.eq_or_lt with h | h
  · rw [h]; exact csInf_le (critSet_bddBelow v i) hmem
  · refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases le_or_gt (v i) t with h1 | h1
    · exact (csInf_le (critSet_bddBelow v i) hmem).trans h1
    · refine csInf_le (critSet_bddBelow v i) ⟨⟨?_, h1.le.trans (hv i).2⟩, ?_⟩
      · exact hs.1.trans ((le_max_left _ _).trans ht.le)
      · unfold vickWins
        simp only [Function.update_self]
        refine ⟨(le_max_left _ _).trans ht.le, ?_⟩
        have h2 : cnt (Ici t) v ≤ k := by
          rcases hkn.eq_or_lt with h | h
          · rw [h]; exact cnt_le _ _
          · by_contra hcon
            push Not at hcon
            have := (le_ordStat_iff v (by omega : 1 ≤ k + 1) (by omega) t).2 hcon
            linarith [le_max_right s (ordStat v (k + 1))]
        rw [cntOn_erase _ v i, if_pos (show v i ∈ Ici t from h1.le)] at h2
        refine lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_) h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hj ⊢
        have hji : j ≠ i := by rintro rfl; exact absurd hj.2 (beats_irrefl _ _ _)
        refine ⟨hji, ?_⟩
        have h3 := hj.2
        unfold beats at h3
        rw [Function.update_self, Function.update_of_ne hji] at h3
        rcases h3 with h3 | h3
        · exact h3.le
        · exact h3.1.ge

end RMUA
