import RobustMultiUnitAuctions.Theorem5

/-!
# Generous second-price auctions (Appendix F)

`genAuction ℓ` sells one unit. It draws a reserve from `ℓ` and runs the second-price auction, except that
a highest bidder is always served when all rivals bid exactly the floor `a`. `Rev_gen` is the generous revenue formula from an earlier version of the paper.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n : ℕ} {a s lam : ℝ}

/-- All rivals of `i` bid the floor. -/
def floorRivals (a : ℝ) (v : Fin n → ℝ) (i : Fin n) : Prop := ∀ j, j ≠ i → v j = a

/-- `i` is first in the priority order. -/
def isFirst (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop := ∀ j, j ≠ i → π i < π j

/-- The generous exception: all rivals bid the floor and `i` is the highest bidder. -/
def genTop (a : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  floorRivals a v i ∧ ∀ j, j ≠ i → beats v π i j

/-- The winning rule of the generous second-price auction with reserve `s`. -/
def genWins (a s : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  vickWins 1 s π v i ∨ genTop a π v i

theorem floorRivals_update {v : Fin n → ℝ} {i : Fin n} {t : ℝ} :
    floorRivals a (Function.update v i t) i ↔ floorRivals a v i := by
  unfold floorRivals
  exact forall₂_congr fun j hj => by rw [Function.update_of_ne hj]

theorem genTop_update {π : Equiv.Perm (Fin n)} {v : Fin n → ℝ} {i : Fin n} {t : ℝ} (hn : 2 ≤ n)
    (hR : floorRivals a v i) : genTop a π (Function.update v i t) i ↔ a < t ∨ (t = a ∧ isFirst π i) := by
  unfold genTop
  rw [floorRivals_update]
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, j ≠ i := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne i
  have e : ∀ j, j ≠ i → (beats (Function.update v i t) π i j ↔ a < t ∨ (t = a ∧ π i < π j)) := fun j hj => by
    unfold beats; rw [Function.update_self, Function.update_of_ne hj, hR j hj]
  constructor
  · rintro ⟨-, h⟩
    rcases lt_or_ge a t with h1 | h1
    · exact Or.inl h1
    · have h2 : t = a := (((e j₀ hj₀).1 (h j₀ hj₀)).resolve_left (not_lt.2 h1)).1
      exact Or.inr ⟨h2, fun j hj => (((e j hj).1 (h j hj)).resolve_left (not_lt.2 h1)).2⟩
  · rintro (h | ⟨h, h1⟩)
    · exact ⟨hR, fun j hj => (e j hj).2 (Or.inl h)⟩
    · exact ⟨hR, fun j hj => (e j hj).2 (Or.inr ⟨h, h1 j hj⟩)⟩

theorem vick_update_floor {π : Equiv.Perm (Fin n)} {v : Fin n → ℝ} {i : Fin n} {t : ℝ}
    (hR : floorRivals a v i) (has : a ≤ s) :
    vickWins 1 s π (Function.update v i t) i ↔ s ≤ t ∧ (a < s ∨ a < t ∨ isFirst π i) := by
  classical
  unfold vickWins
  rw [Function.update_self, Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine and_congr_right fun hst => ?_
  constructor
  · intro h
    rcases has.eq_or_lt with h1 | h1
    · right
      rcases lt_or_ge a t with h2 | h2
      · exact Or.inl h2
      · refine Or.inr fun j hj => ?_
        have h3 := h (Finset.mem_univ j)
        have ht : t = a := le_antisymm h2 (h1 ▸ hst)
        rw [Function.update_of_ne hj, hR j hj] at h3
        by_contra h4
        refine h3 ⟨h1.ge, Or.inr ⟨by rw [Function.update_self, Function.update_of_ne hj, hR j hj, ht], ?_⟩⟩
        exact lt_of_le_of_ne (not_lt.1 h4) fun h5 => hj (π.injective h5)
    · exact Or.inl h1
  · rintro h j - ⟨h1, h2⟩
    have hj : j ≠ i := by rintro rfl; exact beats_irrefl _ _ _ h2
    unfold beats at h2
    rw [Function.update_self, Function.update_of_ne hj, hR j hj] at h2
    rw [Function.update_of_ne hj, hR j hj] at h1
    rcases h with h | h | h
    · exact not_lt.2 h1 h
    · rcases h2 with h2 | ⟨h2, -⟩ <;> linarith
    · rcases h2 with h2 | ⟨-, h2⟩
      · linarith
      · exact lt_asymm h2 (h j hj)

theorem monoRule_gen (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) : MonoRule a 1 (genWins (n := n) a s π) := by
  intro v i r hr t ht hrt hw
  rcases hw with h | h
  · exact Or.inl (monoRule_vick (a := a) (b := 1) π v i r hr t ht hrt h)
  · have hR : floorRivals a v i := floorRivals_update.1 h.1
    rw [genTop_update hn hR] at h
    refine Or.inr ((genTop_update hn hR).2 ?_)
    rcases h with h | ⟨h, h1⟩
    · exact Or.inl (h.trans_le hrt)
    · rcases hrt.eq_or_lt with h2 | h2
      · exact Or.inr ⟨h2 ▸ h, h1⟩
      · exact Or.inl (h ▸ h2)

theorem gen_cap (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) : {i | genWins a s π v i}.ncard ≤ 1 := by
  classical
  rw [Set.ncard_le_one (Set.toFinite _)]
  have asymm : ∀ {i j}, beats v π i j → ¬ beats v π j i := fun h h' => beats_irrefl _ _ _ (beats_trans h h')
  have key : ∀ i j, vickWins 1 s π v i → genTop a π v j → i = j := fun i j hi hj => by
    by_contra hne
    have h1 := hj.2 i hne
    have h2 : j ∈ ({j | s ≤ v j ∧ beats v π j i} : Finset (Fin n)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, h1⟩
      rcases h1 with h | ⟨h, -⟩
      · exact hi.1.trans h.le
      · exact hi.1.trans h.ge
    have h3 := hi.2
    rw [Nat.lt_one_iff, Finset.card_eq_zero] at h3
    rw [h3] at h2; exact absurd h2 (Finset.notMem_empty _)
  rintro i (hi | hi) j (hj | hj)
  · by_contra hne
    have h1 := hi.2
    have h2 := hj.2
    rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1 h2
    rcases beats_total v π hne with h | h
    · exact h2 (Finset.mem_univ i) ⟨hi.1, h⟩
    · exact h1 (Finset.mem_univ j) ⟨hj.1, h⟩
  · exact key i j hi hj
  · exact (key j i hj hi).symm
  · by_contra hne
    exact asymm (hi.2 j (Ne.symm hne)) (hj.2 i hne)

/-- Winning rule at coins `((format, reserve), priority)`; the format is ignored. -/
def genRule (a : ℝ) (ω : (Bool × ℝ) × Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  genWins a ω.1.2 ω.2 v i

theorem measurableSet_genRule (i : Fin n) :
    MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | genRule a z.1 z.2 i} := by
  refine (measurableSet_vickWins i).union (MeasurableSet.inter ?_ ?_)
  · have : {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | floorRivals a z.2 i} =
        ⋂ j, ⋂ (_ : j ≠ i), {z | z.2 j = a} := by ext z; simp [floorRivals]
    change MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | floorRivals a z.2 i}
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (meas_bid j) measurable_const
  · have : {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | ∀ j, j ≠ i → beats z.2 z.1.2 i j} =
        ⋂ j, ⋂ (_ : j ≠ i), {z | beats z.2 z.1.2 i j} := by ext z; simp
    change MeasurableSet {z : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) | ∀ j, j ≠ i → beats z.2 z.1.2 i j}
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_beats j i

/-- The generous second-price auction with random reserve `ℓ.KV`. -/
noncomputable def genAuction (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hn : 2 ≤ n) (ℓ : Lottery a 1) : CoinMechanism n 1 a 1 :=
  critMech ha0 ha1 (ℓ.coinLaw.prod (permLaw n)) (genRule a) measurableSet_genRule
    (fun ω v _ => gen_cap ω.2 v) (fun ω => monoRule_gen hn ω.2)

theorem genAuction_truthful (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hn : 2 ≤ n) (ℓ : Lottery a 1) :
    (genAuction ha0 ha1 hn ℓ : CoinMechanism n 1 a 1).ExPostTruthful :=
  critMech_exPostTruthful ha0 ha1 (ℓ.coinLaw.prod (permLaw n)) (genRule a) measurableSet_genRule
    (fun ω v _ => gen_cap ω.2 v) (fun ω => monoRule_gen hn ω.2)

/-! ### Payments -/

open Classical in
/-- The change in buyer `i`'s payment when the rule becomes generous. -/
noncomputable def genGain (a s : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if floorRivals a v i ∧ a < s then
    (if a < v i ∨ isFirst π i then a else 0) - (if s ≤ v i then s else 0) else 0

theorem gen_pay (ha1 : a < 1) (hn : 2 ≤ n) (hs : s ∈ Set.Icc a 1) (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ}
    (hv : v ∈ box n a 1) (i : Fin n) :
    critPay a 1 (genWins a s π) v i = critPay a 1 (vickWins 1 s π) v i + genGain a s π v i := by
  classical
  have hvu : Function.update v i (v i) = v := Function.update_eq_self i v
  by_cases hR : floorRivals a v i
  swap
  · have e : ∀ t, genWins a s π (Function.update v i t) i ↔ vickWins 1 s π (Function.update v i t) i := fun t =>
      ⟨fun h => h.resolve_right fun h => hR (floorRivals_update.1 h.1), Or.inl⟩
    have e0 : genWins a s π v i ↔ vickWins 1 s π v i := by have := e (v i); rwa [hvu] at this
    have hg : genGain a s π v i = 0 := by unfold genGain; rw [if_neg fun h => hR h.1]
    rw [hg, add_zero]
    unfold critPay
    simp only [e, e0]
  -- all rivals at the floor
  have eT := fun t => genTop_update (π := π) (t := t) hn hR
  have eV := fun t => vick_update_floor (π := π) (t := t) hR hs.1
  have eW : ∀ t, t ∈ Set.Icc a 1 → (genWins a s π (Function.update v i t) i ↔ a < t ∨ (t = a ∧ isFirst π i)) := by
    intro t ht
    unfold genWins; rw [eT, eV]
    refine ⟨fun h => h.elim (fun h => ?_) id, Or.inr⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · right
      rcases h.2 with h2 | h2 | h2
      · linarith [h.1]
      · linarith
      · exact ⟨h1.symm, h2⟩
    · exact Or.inl h1
  have pg : critPay a 1 (genWins a s π) v i = if a < v i ∨ isFirst π i then a else 0 := by
    unfold critPay
    have h0 : genWins a s π v i ↔ a < v i ∨ isFirst π i := by
      have := eW (v i) (hv i); rw [hvu] at this; rw [this]
      constructor
      · rintro (h | h); exacts [Or.inl h, Or.inr h.2]
      · rintro (h | h)
        · exact Or.inl h
        · rcases (hv i).1.eq_or_lt with h1 | h1
          · exact Or.inr ⟨h1.symm, h⟩
          · exact Or.inl h1
    simp only [h0]
    split_ifs with h
    · refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_csInf ⟨v i, hv i, ?_⟩ fun t ht => ht.1.1)
      · refine (csInf_le (critSet_bddBelow v i) (a := min 1 (a + ε)) ⟨⟨le_min ha1.le (by linarith), min_le_left _ _⟩, ?_⟩).trans
          (min_le_right _ _)
        exact (eW _ ⟨le_min ha1.le (by linarith), min_le_left _ _⟩).2 (Or.inl (lt_min ha1 (by linarith)))
      · rw [hvu]; exact h0.2 h
    · rfl
  rcases hs.1.eq_or_lt with h1 | h1
  · -- reserve at the floor: the two rules agree
    have hg : genGain a s π v i = 0 := by
      unfold genGain; rw [if_neg fun h => absurd h.2 (by rw [h1]; exact lt_irrefl _)]
    rw [hg, add_zero]
    have e : ∀ t, t ∈ Set.Icc a 1 → (genWins a s π (Function.update v i t) i ↔ vickWins 1 s π (Function.update v i t) i) := by
      intro t ht
      rw [eW t ht, eV, ← h1]
      constructor
      · rintro (h | h)
        · exact ⟨h.le, Or.inr (Or.inl h)⟩
        · exact ⟨h.1.ge, Or.inr (Or.inr h.2)⟩
      · rintro ⟨h2, h | h | h⟩
        · exact absurd h (lt_irrefl _)
        · exact Or.inl h
        · rcases h2.eq_or_lt with h3 | h3
          · exact Or.inr ⟨h3.symm, h⟩
          · exact Or.inl h3
    have e0 : genWins a s π v i ↔ vickWins 1 s π v i := by have := e (v i) (hv i); rwa [hvu] at this
    have e1 : {t | t ∈ Set.Icc a 1 ∧ genWins a s π (Function.update v i t) i} =
        {t | t ∈ Set.Icc a 1 ∧ vickWins 1 s π (Function.update v i t) i} := by
      ext t; exact and_congr_right fun ht => e t ht
    unfold critPay; rw [e1]; simp only [e0]
  · have hg : genGain a s π v i = (if a < v i ∨ isFirst π i then a else 0) - (if s ≤ v i then s else 0) := by
      unfold genGain; rw [if_pos ⟨hR, h1⟩]
    have pv : critPay a 1 (vickWins 1 s π) v i = if s ≤ v i then s else 0 := by
      unfold critPay
      have h0 : vickWins 1 s π v i ↔ s ≤ v i := by
        have := eV (v i); rw [hvu] at this; rw [this]; exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h1⟩⟩
      simp only [h0]
      split_ifs with h
      · refine le_antisymm (csInf_le (critSet_bddBelow v i) ⟨hs, (eV s).2 ⟨le_rfl, Or.inl h1⟩⟩)
          (le_csInf ⟨s, hs, (eV s).2 ⟨le_rfl, Or.inl h1⟩⟩ fun t ht => ((eV t).1 ht.2).1)
      · rfl
    rw [pg, hg, pv]; ring

/-! ### Expected gain -/

theorem abs_genGain_le (ha0 : 0 ≤ a) (hs : s ∈ Set.Icc a 1) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    |genGain a s π v i| ≤ 1 := by
  classical
  unfold genGain
  have h0 := hs.1; have h1 := hs.2
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

open Classical in
theorem integral_genGain (ha0 : 0 ≤ a) (hn : 2 ≤ n) {F : Measure ℝ} (hF : IsLaw a 1 F) (hs : s ∈ Set.Ioc a 1)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ∫ v, genGain a s π v i ∂(iid n F) = F.real {a} ^ (n - 1) *
      (a * (1 - F.real {a} + F.real {a} * (if isFirst π i then 1 else 0)) - s * wtail F s) := by
  haveI := hF.prob
  set f : ℝ → ℝ := fun t => (if a < t ∨ isFirst π i then a else 0) - (if s ≤ t then s else 0)
  set g : Fin n → ℝ → ℝ := fun j t => if j = i then f t else ({a} : Set ℝ).indicator (fun _ => 1) t
  have e1 : ∀ v, genGain a s π v i = ∏ j, g j (v j) := by
    intro v
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have e2 : ∏ j ∈ Finset.univ.erase i, g j (v j) = if floorRivals a v i then 1 else 0 := by
      have e3 : ∏ j ∈ Finset.univ.erase i, g j (v j) = ∏ j ∈ Finset.univ.erase i, if v j = a then (1 : ℝ) else 0 := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [g]; rw [if_neg (Finset.ne_of_mem_erase hj)]; simp [Set.indicator]
      rw [e3]
      by_cases h : floorRivals a v i
      · rw [if_pos h]
        exact Finset.prod_eq_one fun j hj => if_pos (h j (Finset.ne_of_mem_erase hj))
      · rw [if_neg h]
        unfold floorRivals at h
        push Not at h
        obtain ⟨j, hj, hjd⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) (if_neg hjd)
    rw [e2]; simp only [g, if_true]
    unfold genGain
    by_cases h : floorRivals a v i
    · rw [if_pos ⟨h, hs.1⟩, if_pos h, mul_one]
    · rw [if_neg fun h' => h h'.1, if_neg h, mul_zero]
  simp_rw [e1]
  unfold iid
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := g), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have e4 : ∏ j ∈ Finset.univ.erase i, ∫ t, g j t ∂F = F.real {a} ^ (n - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ => F.real {a}) fun j hj => ?_, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp only [g, if_neg (Finset.ne_of_mem_erase hj)]
    rw [integral_indicator_const _ (measurableSet_singleton a)]
    simp
  have hIoi : F.real (Ioi a) = 1 - F.real {a} := by
    have h1 : F.real (Ici a) = 1 := wtail_eq_one_of_le hF le_rfl
    have h2 : F.real (Ici a) = F.real {a} + F.real (Ioi a) := by
      rw [← Set.Ioi_union_left, Set.union_comm, measureReal_union (by simp) measurableSet_Ioi]
    linarith
  have e5 : ∫ t, g i t ∂F = a * (1 - F.real {a} + F.real {a} * (if isFirst π i then 1 else 0)) - s * wtail F s := by
    simp only [g, if_true]
    have a1 : Integrable (fun t => if a < t ∨ isFirst π i then a else 0) F := by
      refine Integrable.of_bound (C := |a|) (Measurable.ite (by
        by_cases h : isFirst π i
        · simp [h]
        · simp only [h, or_false]; exact measurableSet_Ioi) measurable_const measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs]; split_ifs <;> simp
    have a2 : Integrable ((Ici s).indicator fun _ => s) F := (integrable_const s).indicator measurableSet_Ici
    have e6 : (fun t => if s ≤ t then s else 0) = (Ici s).indicator fun _ => s := by ext t; simp [Set.indicator]
    have e7 : ∫ t, (if a < t ∨ isFirst π i then a else 0) ∂F =
        a * (1 - F.real {a} + F.real {a} * (if isFirst π i then 1 else 0)) := by
      by_cases h : isFirst π i
      · simp [h]
      · simp only [h, or_false, if_false, mul_zero, add_zero]
        have : (fun t => if a < t then a else 0) = (Ioi a).indicator fun _ => a := by ext t; simp [Set.indicator]
        rw [this, integral_indicator_const _ measurableSet_Ioi, hIoi, smul_eq_mul, mul_comm]
    simp only [f]
    have a2' : Integrable (fun t => if s ≤ t then s else 0) F := by rw [e6]; exact a2
    rw [integral_sub a1 a2', e7, e6, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm (F.real (Ici s))]
    rfl
  rw [e4, e5, mul_comm]

open Classical in
theorem avg_isFirst (hn : 2 ≤ n) (i : Fin n) :
    ∫ π, (if isFirst π i then (1 : ℝ) else 0) ∂(permLaw n) = 1 / n := by
  rw [integral_permLaw]
  have h1 := sum_perm_rank (n := n) (Finset.univ.erase i) (i := i) (by simp) (m := 1) (by omega)
  have e : ∀ π : Equiv.Perm (Fin n), (if isFirst π i then (1 : ℝ) else 0) =
      if #{l ∈ Finset.univ.erase i | π l < π i} < 1 then (1 : ℝ) else 0 := fun π => by
    refine if_congr ?_ rfl rfl
    rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    unfold isFirst
    constructor
    · intro h j hj; exact not_lt.2 (h j (Finset.ne_of_mem_erase hj)).le
    · intro h j hj
      exact lt_of_le_of_ne (not_lt.1 (h (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))) fun h' => hj (π.injective h').symm
  simp_rw [e]
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub (by omega)]; simp
  rw [hn1]; field_simp; simp

/-- **The generous revenue formula from an earlier version of the paper.** Revenue of the generous auction equals ordinary revenue plus the gain from the
exception. The factor `ℓ.KV((a,1])` in the first term is `1-β`. -/
theorem Rev_gen (ha0 : 0 ≤ a) (ha1 : a < 1) (hn : 2 ≤ n) (ℓ : Lottery a 1) (hKP : ℓ.KP = 0) {F : Measure ℝ}
    (hF : IsLaw a 1 F) :
    Rev (genAuction ha0 ha1.le hn ℓ).toMechanism F =
      ((∫ s, RV n 1 1 F s ∂ℓ.KV + n * F.real {a} ^ (n - 1) *
        (ℓ.KV.real (Ioc a 1) * (a * (1 - F.real {a} + F.real {a} / n)) -
          ∫ s in Ioc a 1, s * wtail F s ∂ℓ.KV) : ℝ) : EReal) := by
  classical
  haveI := hF.prob
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set μ := ℓ.coinLaw.prod (permLaw n)
  set P : ((Bool × ℝ) × Equiv.Perm (Fin n)) × (Fin n → ℝ) → ℝ := fun z => ∑ i, critPay a 1 (genRule a z.1) z.2 i
  have hPm : Measurable P := Finset.measurable_sum _ fun i _ =>
    measurable_critPay ha1.le measurableSet_genRule (fun ω => monoRule_gen hn ω.2) i
  have hPb : ∀ z, P z ∈ Set.Icc 0 (n * 1 : ℝ) := fun z => by
    refine ⟨Finset.sum_nonneg fun i _ => (critPay_mem ha0 ha1.le _ i).1, ?_⟩
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (critPay_mem ha0 ha1.le _ i).2
      _ = _ := by simp
  have hPI : Integrable P (μ.prod (iid n F)) :=
    Integrable.of_bound (C := n * 1) hPm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hPb z).1]; exact (hPb z).2)
  have hsum : ∀ v, ∑ i, (genAuction ha0 ha1.le hn ℓ).toMechanism.p v i = ∫ ω, P (ω, v) ∂μ := fun v => by
    simp only [P]
    rw [integral_finset_sum]
    · rfl
    · intro i _
      refine Integrable.of_bound (C := 1) (((measurable_critPay ha1.le measurableSet_genRule
        (fun ω => monoRule_gen hn ω.2) i).comp (measurable_id.prodMk measurable_const :
          Measurable fun ω : (Bool × ℝ) × Equiv.Perm (Fin n) => (ω, v))).aestronglyMeasurable)
        (Eventually.of_forall fun ω => ?_)
      have := critPay_mem (W := genRule a ω) ha0 ha1.le v i
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  have hsI : Integrable (fun v => ∑ i, (genAuction ha0 ha1.le hn ℓ).toMechanism.p v i) (iid n F) := by
    simp_rw [hsum]; exact hPI.integral_prod_right
  unfold Rev
  rw [eexp_of_integrable hsI, EReal.coe_eq_coe_iff]
  simp_rw [hsum]
  rw [← integral_integral_swap (f := fun ω v => P (ω, v)) hPI, integral_prod _ hPI.integral_prod_left]
  have h3 := hPI.integral_prod_left.integral_prod_left
  rw [ℓ.integral_coinLaw h3, hKP, integral_zero_measure, add_zero]
  have hgm : ∀ s π i, Measurable fun v : Fin n → ℝ => genGain a s π v i := fun s π i => by
    unfold genGain
    have hfl : MeasurableSet {v : Fin n → ℝ | floorRivals a v i ∧ a < s} := by
      have : {v : Fin n → ℝ | floorRivals a v i} = ⋂ j, ⋂ (_ : j ≠ i), {v | v j = a} := by ext z; simp [floorRivals]
      have h1 : MeasurableSet {v : Fin n → ℝ | floorRivals a v i} := by
        rw [this]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_eq_fun (measurable_pi_apply j) measurable_const
      exact h1.inter (MeasurableSet.const _)
    refine Measurable.ite hfl (Measurable.sub (Measurable.ite ?_ measurable_const measurable_const)
      (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) measurable_const measurable_const)) measurable_const
    exact (measurableSet_lt measurable_const (measurable_pi_apply i)).union (MeasurableSet.const _)
  have hgI : ∀ s ∈ Set.Icc a 1, ∀ π i, Integrable (fun v : Fin n → ℝ => genGain a s π v i) (iid n F) := fun s hs π i =>
    Integrable.of_bound (C := 1) (hgm s π i).aestronglyMeasurable (Eventually.of_forall fun v => abs_genGain_le ha0 hs π v i)
  -- revenue at one reserve and priority
  have hone : ∀ s ∈ Set.Icc a 1, ∀ π, ∫ v, P (((false, s), π), v) ∂(iid n F) =
      RV n 1 1 F s + ∑ i, ∫ v, genGain a s π v i ∂(iid n F) := by
    intro s hs π
    have hvI : Integrable (fun v => ∑ i, critPay a 1 (vickWins 1 s π) v i) (iid n F) := by
      have e : (fun v : Fin n → ℝ => ∑ i, critPay a 1 (vickWins 1 s π) v i) = fun v => lotPay 1 a 1 ((false, s), π) v := by
        ext v; simp [lotPay, lotteryWins_false]
      rw [e]
      refine Integrable.of_bound (C := n * 1) ((measurable_lotPay ha1.le).comp
        (measurable_const.prodMk measurable_id : Measurable fun v : Fin n → ℝ => (((false, s), π), v))).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      have := lotPay_mem (n := n) (k := 1) ha0 ha1.le ((false, s), π) v
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
    rw [← integral_vick hF ha0 hs (by omega : 1 ≤ n) π, ← integral_finset_sum _ fun i _ => hgI s hs π i,
      ← integral_add hvI (integrable_finset_sum _ fun i _ => hgI s hs π i)]
    refine integral_congr_ae ?_
    filter_upwards [hF.ae_box (n := n)] with v hv
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => gen_pay ha1 hn hs π hv i
  set l := F.real {a}
  have hπ : ∀ s ∈ Set.Icc a 1, ∫ π, ∫ v, P (((false, s), π), v) ∂(iid n F) ∂(permLaw n) =
      RV n 1 1 F s + (Ioc a 1).indicator (fun s => n * l ^ (n - 1) * (a * (1 - l + l / n) - s * wtail F s)) s := by
    intro s hs
    simp_rw [hone s hs]
    have hfin : ∀ f : Equiv.Perm (Fin n) → ℝ, Integrable f (permLaw n) := fun f => Integrable.of_finite
    rw [integral_add (hfin _) (hfin _), integral_const, probReal_univ, one_smul]
    congr 1
    rcases hs.1.eq_or_lt with h1 | h1
    · have h2 : s ∉ Ioc a 1 := fun h => absurd h.1 (by rw [h1]; exact lt_irrefl _)
      rw [Set.indicator_of_notMem h2]
      have h3 : ∀ (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n), genGain a s π v i = 0 := fun π v i => by
        unfold genGain; rw [if_neg fun h => absurd h.2 (by rw [h1]; exact lt_irrefl _)]
      simp [h3]
    · have hs' : s ∈ Ioc a 1 := ⟨h1, hs.2⟩
      rw [Set.indicator_of_mem hs', integral_finset_sum _ fun i _ => hfin _]
      simp_rw [integral_genGain ha0 hn hF hs' _ _]
      have h4 : ∀ i : Fin n, ∫ π, l ^ (n - 1) * (a * (1 - l + l * (if isFirst π i then 1 else 0)) - s * wtail F s) ∂(permLaw n) =
          l ^ (n - 1) * (a * (1 - l + l / n) - s * wtail F s) := fun i => by
        rw [integral_const_mul, integral_sub (hfin _) (hfin _), integral_const_mul, integral_add (hfin _) (hfin _),
          integral_const_mul, avg_isFirst hn i]
        simp only [integral_const, probReal_univ, smul_eq_mul]; ring
      rw [Finset.sum_congr rfl fun i _ => h4 i]; simp; ring
  have hwm : Measurable (wtail F) := measurable_wtail F
  have iw : Integrable (fun s => s * wtail F s) ℓ.KV := by
    refine Integrable.of_bound (C := 1) (measurable_id.mul hwm).aestronglyMeasurable (ℓ.suppV.mono fun s hs => ?_)
    have h1 : (0 : ℝ) ≤ wtail F s := measureReal_nonneg
    have h2 : wtail F s ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha0.trans hs.1) h1)]
    exact mul_le_one₀ hs.2 h1 h2
  have iR : Integrable (RV n 1 1 F) ℓ.KV := by
    have h1 := (integrable_wtail_comp ℓ.suppV F (continuous_A (n := n) (k := 1)) 0).add
      (integrable_tail_integral (n := n) (k := 1) ℓ.suppV F)
    exact h1.congr (Eventually.of_forall fun s => by simp [RV])
  have iG : Integrable (fun s => n * l ^ (n - 1) * (a * (1 - l + l / n) - s * wtail F s)) ℓ.KV :=
    ((integrable_const _).sub iw).const_mul _
  rw [integral_congr_ae (ℓ.suppV.mono fun s hs => hπ s hs), integral_add iR (iG.indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc, integral_const_mul,
    integral_sub (integrable_const _) iw.integrableOn]
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

end RMUA
