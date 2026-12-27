import RobustMultiUnitAuctions.AppendixF
import RobustMultiUnitAuctions.PrintedForms

/-!
# Standard mechanisms for a single unit (Appendix F)

A generous auction, `genAuction ℓ`, is a second-price auction with a random reserve `ℓ.KV` and one exception: if the second-highest bid is
exactly the floor `a`, it always sells to a highest bidder. `generous_iff` states the definition in the words of the appendix.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n : ℕ} {a s lam : ℝ}

/-- **The definition of a generous auction.** At bids in `[a,1]`, buyer `i` wins at reserve `s` in two cases. Either she wins the second-price
auction with reserve `s`, or she is a highest bidder, the second-highest bid is exactly `a`, and she comes first in the priority order among the
highest bidders. -/
theorem generous_iff (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)} {v : Fin n → ℝ} (hv : v ∈ box n a 1) (i : Fin n) :
    genWins a s π v i ↔ vickWins 1 s π v i ∨ ((∀ j, j ≠ i → beats v π i j) ∧ ordStat v 2 = a) := by
  have key : (∀ j, j ≠ i → beats v π i j) → (floorRivals a v i ↔ ordStat v 2 = a) := fun hb => by
    have hmax : ∀ j, v j ≤ v i := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact le_rfl
      · rcases hb j hj with h | ⟨h, -⟩
        · exact h.le
        · exact h.ge
    have h2 : ∀ z, z < ordStat v 2 ↔ 2 ≤ cnt (Set.Ioi z) v := fun z => lt_ordStat_iff v (by norm_num) hn z
    classical
    have hc : ∀ z, cnt (Set.Ioi z) v = #(Finset.univ.filter fun j => v j ∈ Set.Ioi z) := fun z => by unfold cnt; congr
    constructor
    · intro hf
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · rw [h2, hc] at h
        have : (Finset.univ.filter fun j => v j ∈ Set.Ioi a) ⊆ {i} := fun j hj => by
          rw [Finset.mem_singleton]; by_contra hne
          rw [Finset.mem_filter, hf j hne] at hj; exact lt_irrefl a hj.2
        have := Finset.card_le_card this
        rw [Finset.card_singleton] at this; omega
      · obtain ⟨z, hz1, hz2⟩ := exists_between h
        refine absurd ((h2 z).2 ?_) (not_lt.2 hz1.le)
        rw [hc, Finset.filter_true_of_mem (p := fun j => v j ∈ Set.Ioi z) fun j _ => hz2.trans_le (hv j).1]
        simpa using hn
    · intro h j hj
      refine le_antisymm (not_lt.1 fun hlt => ?_) (hv j).1
      refine absurd ((h2 a).2 ?_) (by rw [h]; exact lt_irrefl _)
      rw [hc]
      have : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter fun j => v j ∈ Set.Ioi a := fun l hl => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hl
        rw [Finset.mem_filter]
        rcases hl with rfl | rfl
        · exact ⟨Finset.mem_univ _, hlt.trans_le (hmax j)⟩
        · exact ⟨Finset.mem_univ _, hlt⟩
      have := Finset.card_le_card this
      rwa [Finset.card_pair (Ne.symm hj)] at this
  unfold genWins genTop
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h2, (key h2).1 h1⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(key h1).2 h2, h1⟩

/-- A generous auction is standard. -/
theorem generous_standard (h0 : 0 ≤ a) (h1 : a ≤ 1) (hn : 2 ≤ n) (ℓ : Lottery a 1) :
    (genAuction h0 h1 hn ℓ).toMechanism ∈ standard n 1 a 1 := by
  intro v _ i hi
  change (ℓ.coinLaw.prod (permLaw n)).real {ω | genRule a ω v i} = 0
  rw [lt_ordStat_iff _ le_rfl (by omega : 1 ≤ n)] at hi
  classical
  have hc : cnt (Ioi (v i)) v = #(Finset.univ.filter fun j => v j ∈ Ioi (v i)) := by unfold cnt; congr
  rw [hc] at hi
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hi
  have hj : v i < v j := (Finset.mem_filter.1 hj).2
  have : {ω : (Bool × ℝ) × Equiv.Perm (Fin n) | genRule a ω v i} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro (h | h)
    · have h3 := h.2
      rw [Nat.lt_one_iff, Finset.card_eq_zero] at h3
      have : j ∈ ({j | ω.1.2 ≤ v j ∧ beats v ω.2 j i} : Finset (Fin n)) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1.trans hj.le, Or.inl hj⟩
      rw [h3] at this; exact absurd this (Finset.notMem_empty _)
    · rcases h.2 j (fun e => by rw [e] at hj; exact lt_irrefl _ hj) with h3 | ⟨h3, -⟩
      · exact lt_asymm h3 hj
      · exact hj.ne h3
  rw [this]; simp

/-- **No generous auction gains at the worst case without a reserve.** Each value is `1` with probability `π₀` and `a` otherwise. Whatever its
reserve, a generous auction then has the same `λ`-regret `V_a` as the auction without a reserve. -/
theorem generous_loss_worst (hn : 2 ≤ n) (hlam : 0 < lam) (h0 : 0 ≤ a) (h1 : a < 1) (ℓ : Lottery a 1) (hKP : ℓ.KP = 0) :
    loss lam (genAuction h0 h1.le hn ℓ).toMechanism (gapLaw a (pZero n 1 lam) 1) = ((Va n 1 lam a : ℝ) : EReal) := by
  have hkn : 1 < n := by omega
  have hp := (pZero_spec (n := n) le_rfl hkn hlam).1
  set π := pZero n 1 lam
  have hG := isLaw_gap h1.le one_pos le_rfl hp.1 hp.2.le
  haveI := hG.prob
  haveI := reserve_prob ℓ hKP
  have e0 : lotLoss n 1 a 1 lam (fixedLottery a ⟨le_rfl, h1.le⟩) (gapLaw a π 1) = Va n 1 lam a :=
    (noReserve_worst le_rfl hkn hlam h1 rfl rfl hG).2.2 rfl
  rw [lotLoss_reserve _ rfl] at e0
  have e1 : ∫ s, RV n 1 1 (gapLaw a π 1) s ∂(fixedLottery a (⟨le_rfl, h1.le⟩ : a ∈ Set.Icc a 1)).KV = RV n 1 1 (gapLaw a π 1) a :=
    integral_dirac _ _
  rw [e1] at e0
  rw [loss_gen h0 h1 hn ℓ hKP hG, EReal.coe_eq_coe_iff, lotLoss_reserve ℓ hKP, ← e0, gap_atom_floor h1.le one_pos le_rfl hp.1 hp.2.le h1]
  set c : ℝ := n * (1 - π) ^ (n - 1)
  set m : ℝ := a * (1 - (1 - π) + (1 - π) / n)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  -- a reserve above the floor and the exception together earn as much as no reserve
  have hD : D n 1 π = (1 - π) ^ (n - 1) := D_single π
  have hL : n * L n 1 π = (1 - π) ^ n := by
    have := J_single (by omega : 1 ≤ n) π
    unfold J at this
    rw [hD, ← pow_succ', Nat.sub_add_cancel (by omega)] at this
    have h3 : L n 1 π = (1 - π) ^ n - ((n : ℝ) - 1) / n * (1 - π) ^ n := by linarith
    rw [h3]; field_simp; ring
  have key : ∀ s ∈ Set.Ioc a 1, RV n 1 1 (gapLaw a π 1) s + (c * m - c * (s * wtail (gapLaw a π 1) s)) = RV n 1 1 (gapLaw a π 1) a := by
    intro s hs
    rw [RV_gap_low h1.le one_pos le_rfl hp.1 hp.2.le hs.1 hs.2, RV_gap_floor h1.le one_pos le_rfl hp.1 hp.2.le le_rfl hkn,
      wtail_gap_low h1.le one_pos le_rfl hp.1 hp.2.le hs.1 hs.2, A_sub_C, hD]
    have hg : (n : ℝ) * (1 - π) ^ (n - 1) * gg n 1 π = c * π + n * L n 1 π := by
      unfold gg; rw [hD]
      have : (1 - π) ^ (n - 1) ≠ 0 := (pow_pos (sub_pos.2 hp.2) _).ne'
      simp only [c]; field_simp
    have hm : c * m = a * (c * π) + a * (1 - π) ^ n := by
      have : (1 - π) ^ n = (1 - π) ^ (n - 1) * (1 - π) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      simp only [c, m]; rw [this]; field_simp; ring
    rw [hm]
    rw [hL] at hg
    simp only [c] at hg ⊢
    linear_combination (-a) * hg
  have i1 := integrable_RV (n := n) (k := 1) ℓ (F := gapLaw a π 1)
  have i2 : Integrable (fun s => s * wtail (gapLaw a π 1) s) ℓ.KV := by
    simpa using integrable_wtail_comp ℓ.suppV (gapLaw a π 1) continuous_id 0
  have i3 : IntegrableOn (fun s => c * m - c * (s * wtail (gapLaw a π 1) s)) (Set.Ioc a 1) ℓ.KV :=
    ((integrable_const _).sub (i2.const_mul c)).integrableOn
  have e2 : ∫ s, (RV n 1 1 (gapLaw a π 1) s + (Set.Ioc a 1).indicator (fun s => c * m - c * (s * wtail (gapLaw a π 1) s)) s) ∂ℓ.KV =
      RV n 1 1 (gapLaw a π 1) a := by
    rw [integral_congr_ae (g := fun _ => RV n 1 1 (gapLaw a π 1) a) (ℓ.suppV.mono fun s hs => ?_)]
    · simp
    · beta_reduce
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, Set.indicator_of_notMem (show a ∉ Set.Ioc a 1 by simp), add_zero]
      · rw [Set.indicator_of_mem (show s ∈ Set.Ioc a 1 from ⟨h, hs.2⟩)]; exact key s ⟨h, hs.2⟩
  rw [integral_add i1 (i3.integrable_indicator measurableSet_Ioc), integral_indicator measurableSet_Ioc,
    integral_sub (integrable_const _) (i2.const_mul c).integrableOn, integral_const_mul c (fun s => s * wtail (gapLaw a π 1) s)] at e2
  simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at e2
  linear_combination -e2

/-- **Appendix F, first part.** Whatever its reserve distribution on `[a,1]`, every generous auction has a worst-case `λ`-regret of at least
`V_a`. If `a<a₀`, it is therefore strictly worse than the best common random reserve, which is optimal among standard mechanisms. -/
theorem generous_worse_all (hn : 2 ≤ n) (hlam : 0 < lam) (h0 : 0 ≤ a) (h1 : a < 1) (ℓ : Lottery a 1) (hKP : ℓ.KP = 0) :
    ((Va n 1 lam a : ℝ) : EReal) ≤ worstLoss lam (genAuction h0 h1.le hn ℓ).toMechanism ∧
    value lam (standard n 1 a 1) = value lam (randReserve n 1 a 1) ∧
    (a < aZero n 1 lam → value lam (randReserve n 1 a 1) < worstLoss lam (genAuction h0 h1.le hn ℓ).toMechanism ∧
      ∃ M ∈ randReserve n 1 a 1, IsOptimal lam (standard n 1 a 1) M ∧ worstLoss lam M < worstLoss lam (genAuction h0 h1.le hn ℓ).toMechanism) := by
  have hkn : 1 < n := by omega
  have hp := (pZero_spec (n := n) le_rfl hkn hlam).1
  have hle : ((Va n 1 lam a : ℝ) : EReal) ≤ worstLoss lam (genAuction h0 h1.le hn ℓ).toMechanism := by
    rw [← generous_loss_worst hn hlam h0 h1 ℓ hKP]
    exact le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam _ F) _ (isLaw_gap h1.le one_pos le_rfl hp.1 hp.2.le)
  have hstd := std_single (n := n) le_rfl hkn hlam h0 h1 rfl
  refine ⟨hle, hstd, fun h => ?_⟩
  have hlt : value lam (randReserve n 1 a 1) < worstLoss lam (genAuction h0 h1.le hn ℓ).toMechanism := by
    refine ((randomize_iff le_rfl hkn hlam h0 h1).2 h).trans_le ((value_mono noReserve_subset).trans ?_)
    rw [noReserve_value le_rfl hkn hlam h0 h1]; exact hle
  obtain ⟨-, -, -, H⟩ := theorem4_printed (n := n) le_rfl hkn hlam
  obtain ⟨ℓ₀, F, -, -, hopt, -⟩ := H a h0 h1
  have hopt := hopt.1
  exact ⟨hlt, _, hopt.1, ⟨randReserve_subset le_rfl hopt.1, hopt.2.trans hstd.symm⟩, hopt.2.trans_lt hlt⟩

/-- **Appendix F, second part.** If `a≥a₀`, the generous auction whose reserve is always `a` is the auction without a reserve, and it is optimal
among standard mechanisms. -/
theorem generous_floor (hn : 2 ≤ n) (hlam : 0 < lam) (h0 : 0 ≤ a) (h1 : a < 1) (h : aZero n 1 lam ≤ a) :
    let M := (genAuction h0 h1.le hn (fixedLottery a ⟨le_rfl, h1.le⟩)).toMechanism
    let M₀ := (vick n 1 h0 h1.le (by omega) a ⟨le_rfl, h1.le⟩).toMechanism
    IsOptimal lam (standard n 1 a 1) M₀ ∧ IsOptimal lam (standard n 1 a 1) M ∧
    (∀ (π : Equiv.Perm (Fin n)), ∀ v ∈ box n a 1, ∀ i, genWins a a π v i ↔ vickWins 1 a π v i) := by
  intro M M₀
  have hkn : 1 < n := by omega
  have hS := (aS_order (n := n) le_rfl hkn hlam).2.2.2 rfl
  have hopt : IsOptimal lam (standard n 1 a 1) M₀ := (std_noReserve_iff le_rfl hkn hlam h0 h1).2 (hS ▸ h)
  have hw : worstLoss lam M = worstLoss lam M₀ := by
    refine iSup_congr fun F => iSup_congr fun hF => ?_
    have e1 := loss_gen (lam := lam) h0 h1 hn (fixedLottery a ⟨le_rfl, h1.le⟩) rfl hF
    have e2 := loss_lottery (n := n) (k := 1) h0 h1.le (by omega) (fixedLottery a ⟨le_rfl, h1.le⟩) lam hF
    refine e1.trans (Eq.trans ?_ e2.symm)
    have h3 : (fixedLottery a (⟨le_rfl, h1.le⟩ : a ∈ Set.Icc a 1)).KV (Set.Ioc a 1) = 0 := by
      change Measure.dirac a (Set.Ioc a 1) = 0
      rw [Measure.dirac_apply' _ measurableSet_Ioc]; simp
    rw [measureReal_def (μ := (fixedLottery a (⟨le_rfl, h1.le⟩ : a ∈ Set.Icc a 1)).KV), h3, Measure.restrict_eq_zero.2 h3]; simp
  refine ⟨hopt, ⟨generous_standard h0 h1.le hn _, hw.trans hopt.2⟩, fun π v hv i => ⟨?_, Or.inl⟩⟩
  rintro (h3 | h3)
  · exact h3
  · refine ⟨(hv i).1, ?_⟩
    classical
    rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨-, hj⟩
    rcases eq_or_ne j i with rfl | hne
    · exact beats_irrefl _ _ _ hj
    · exact beats_irrefl _ _ _ (beats_trans hj (h3.2 j hne))

end RMUA
