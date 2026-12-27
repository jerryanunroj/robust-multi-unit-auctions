import RobustMultiUnitAuctions.Grade
import RobustMultiUnitAuctions.Ratio

/-!
# Expected allocations can be implemented (Section 2.1)

The class `Mechanism` records probabilities of service and expected payments. Every such mechanism is
induced by explicit coins that never serve more than `k` distinct buyers. The construction is systematic
sampling: draw `U` uniformly on `[0,1)` and serve buyer `i` when an integer lies between the two partial
sums `x_1+…+x_{i-1}+U` and `x_1+…+x_i+U`. Hence values and ratios are the same whether the seller's class is
described by `Mechanism` or by `CoinMechanism`.
-/

namespace RMUA
open Finset MeasureTheory Set

variable {n k : ℕ} {a b lam : ℝ}

theorem integral_floor_add (s : ℝ) : ∫ u in (0 : ℝ)..1, (⌊s + u⌋ : ℝ) = s := by
  have hfr : ∀ t : ℝ, ∫ u in t..(t + 1), Int.fract u = 1 / 2 := fun t => by
    have hp : Function.Periodic (Int.fract : ℝ → ℝ) 1 := Int.fract_periodic ℝ
    rw [hp.intervalIntegral_add_eq t 0, zero_add]
    have : ∫ u in (0 : ℝ)..1, Int.fract u = ∫ u in (0 : ℝ)..1, u := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by simp [ae_iff]
      filter_upwards [hne] with t ht ht'
      rw [Set.uIoc_of_le zero_le_one] at ht'
      exact Int.fract_eq_self.2 ⟨ht'.1.le, lt_of_le_of_ne ht'.2 ht⟩
    rw [this]; simp
  have h1 : ∫ u in (0 : ℝ)..1, Int.fract (s + u) = 1 / 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun u => Int.fract u) s, add_zero]; exact hfr s
  have hi : IntervalIntegrable (fun u => Int.fract (s + u)) volume 0 1 := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      ((measurable_fract.comp (measurable_const_add s)).aestronglyMeasurable) (Filter.Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _), norm_one]; exact (Int.fract_lt_one _).le
  have h2 : ∀ u, ((⌊s + u⌋ : ℤ) : ℝ) = (s + u) - Int.fract (s + u) := fun u => by
    have := Int.floor_add_fract (s + u); linarith
  simp_rw [h2]
  have hj : IntervalIntegrable (fun u => s + u) volume 0 1 := (continuous_const.add continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hj hi, h1,
    intervalIntegral.integral_add (by simp) (continuous_id'.intervalIntegrable _ _)]
  simp

/-- Partial sums of the allocation probabilities. -/
noncomputable def Mechanism.psum (M : Mechanism n k a b) (v : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin n, if (j : ℕ) < m then M.x v j else 0

theorem Mechanism.psum_succ (M : Mechanism n k a b) (v : Fin n → ℝ) (i : Fin n) :
    M.psum v (i + 1) = M.psum v i + M.x v i := by
  unfold Mechanism.psum
  have : ∀ j : Fin n, (if (j : ℕ) < i + 1 then M.x v j else 0) =
      (if (j : ℕ) < i then M.x v j else 0) + if j = i then M.x v j else 0 := fun j => by
    by_cases h1 : (j : ℕ) < i
    · have : j ≠ i := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, this, Nat.lt_succ_of_lt h1]
    · by_cases h2 : j = i
      · subst h2; simp
      · have h3 : ¬ (j : ℕ) < i + 1 := fun h => h2 (Fin.ext (by omega))
        simp [h1, h2, h3]
  simp_rw [this, Finset.sum_add_distrib]; simp

/-- Buyers served at the coin `u`. -/
def Mechanism.served (M : Mechanism n k a b) (u : ℝ) (v : Fin n → ℝ) : Set (Fin n) :=
  {i | u ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊M.psum v i + u⌋ < ⌊M.psum v (i + 1) + u⌋}

theorem Mechanism.measurable_psum (M : Mechanism n k a b) (m : ℕ) : Measurable fun v => M.psum v m := by
  unfold Mechanism.psum
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs
  · exact M.meas_x j
  · exact measurable_const

theorem Mechanism.measurableSet_served (M : Mechanism n k a b) (i : Fin n) :
    MeasurableSet {z : ℝ × (Fin n → ℝ) | i ∈ M.served z.1 z.2} := by
  have h1 : ∀ m, Measurable fun z : ℝ × (Fin n → ℝ) => ⌊M.psum z.2 m + z.1⌋ := fun m =>
    Int.measurable_floor.comp (((M.measurable_psum m).comp measurable_snd).add measurable_fst)
  exact (measurable_fst measurableSet_Ico).inter (measurableSet_lt (h1 _) (h1 _))

theorem Mechanism.served_card (M : Mechanism n k a b) (u : ℝ) {v : Fin n → ℝ} (hv : v ∈ box n a b) :
    (M.served u v).ncard ≤ k := by
  classical
  by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
  swap
  · have : M.served u v = ∅ := by ext i; simp only [Mechanism.served, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => hu h.1
    rw [this]; simp
  set f : ℕ → ℤ := fun m => ⌊M.psum v m + u⌋
  have hstep : ∀ i : Fin n, f i ≤ f (i + 1) := fun i => by
    refine Int.floor_mono ?_
    rw [M.psum_succ v i]; linarith [M.x_nonneg v hv i]
  have h1 : (M.served u v).ncard = ∑ i : Fin n, if f i < f (i + 1) then 1 else 0 := by
    have : M.served u v = ((Finset.univ.filter fun i : Fin n => f i < f (i + 1) : Finset (Fin n)) : Set (Fin n)) := by
      ext i; simp [Mechanism.served, hu.1, hu.2, f]
    rw [this, Set.ncard_coe_finset, Finset.card_filter]
  have h2 : ((M.served u v).ncard : ℤ) ≤ f n - f 0 := by
    rw [h1]; push_cast
    calc ∑ i : Fin n, (if f i < f (i + 1) then (1 : ℤ) else 0) ≤ ∑ i : Fin n, (f (i + 1) - f i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with h
          · omega
          · linarith [hstep i]
      _ = f n - f 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i) n, Finset.sum_range_sub]
  have h3 : f 0 = 0 := by
    simp only [f, Mechanism.psum]; simp [Int.floor_eq_zero_iff, hu.1, hu.2]
  have h4 : f n ≤ k := by
    have h5 : M.psum v n ≤ k := by
      refine le_trans (le_of_eq ?_) (M.feasible v hv)
      unfold Mechanism.psum; exact Finset.sum_congr rfl fun j _ => if_pos j.2
    have : f n < k + 1 := by
      simp only [f]; rw [Int.floor_lt]; push_cast; linarith [hu.2]
    omega
  have : ((M.served u v).ncard : ℤ) ≤ k := by omega
  exact_mod_cast this

theorem Mechanism.served_prob (M : Mechanism n k a b) {v : Fin n → ℝ} (hv : v ∈ box n a b) (i : Fin n) :
    u01.real {u | i ∈ M.served u v} = M.x v i := by
  have hm : MeasurableSet {u | i ∈ M.served u v} :=
    (measurable_id.prodMk measurable_const : Measurable fun u : ℝ => (u, v)) (M.measurableSet_served i)
  have hx0 := M.x_nonneg v hv i
  have hx1 := M.x_le_one v hv i
  have h1 : ∀ u ∈ Set.Ico (0 : ℝ) 1, ({u | i ∈ M.served u v} : Set ℝ).indicator (fun _ => (1 : ℝ)) u =
      (⌊(M.psum v i + M.x v i) + u⌋ : ℝ) - (⌊M.psum v i + u⌋ : ℝ) := fun u hu => by
    set A := ⌊M.psum v i + u⌋ with hA
    set B := ⌊(M.psum v i + M.x v i) + u⌋ with hB
    have h2 : A ≤ B := Int.floor_mono (by linarith)
    have h3 : B ≤ A + 1 := by
      have h4 : B ≤ ⌊(M.psum v i + u) + 1⌋ := Int.floor_mono (by linarith)
      rwa [Int.floor_add_one] at h4
    have hiff : u ∈ {u | i ∈ M.served u v} ↔ A < B := by
      simp only [Mechanism.served, Set.mem_setOf_eq]
      rw [M.psum_succ v i]; exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
    by_cases h5 : A < B
    · rw [Set.indicator_of_mem (hiff.2 h5)]
      have : B = A + 1 := by omega
      rw [this]; push_cast; ring
    · rw [Set.indicator_of_notMem (fun h => h5 (hiff.1 h))]
      have : B = A := by omega
      rw [this]; ring
  have h2 : u01.real {u | i ∈ M.served u v} = ∫ u, ({u | i ∈ M.served u v} : Set ℝ).indicator (fun _ => (1 : ℝ)) u ∂u01 := by
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
  have hint : ∀ s : ℝ, IntervalIntegrable (fun u => (⌊s + u⌋ : ℝ)) volume 0 1 := fun s => by
    refine Monotone.intervalIntegrable fun x y hxy => ?_
    exact_mod_cast Int.floor_mono (by linarith)
  rw [h2]
  unfold u01
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_congr_ae (g := fun u => (⌊(M.psum v i + M.x v i) + u⌋ : ℝ) - (⌊M.psum v i + u⌋ : ℝ))]
  · rw [intervalIntegral.integral_sub (hint _) (hint _), integral_floor_add, integral_floor_add]; ring
  · have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by simp [ae_iff]
    filter_upwards [hne] with t ht ht'
    rw [Set.uIoc_of_le zero_le_one] at ht'
    exact h1 t ⟨ht'.1.le, lt_of_le_of_ne ht'.2 ht⟩

/-- Coins that implement `M`. Each buyer makes her expected payment. -/
noncomputable def Mechanism.toCoins (M : Mechanism n k a b) : CoinMechanism n k a b where
  Ω := ℝ
  μ := u01
  win := M.served
  pay _ v i := M.p v i
  meas_win := M.measurableSet_served
  meas_pay i := (M.meas_p i).comp measurable_snd
  feasible u v hv := M.served_card u hv
  integrable_pay _ _ _ := integrable_const _
  ic v hv i z hz := by
    have hv' : Function.update v i z ∈ box n a b := box_update hv i hz
    rw [M.served_prob hv i, M.served_prob hv' i]
    simpa using M.ic v hv i z hz
  ir v hv i := by rw [M.served_prob hv i]; simpa using M.ir v hv i

/-- **Implementation.** The coins reproduce every allocation probability and expected payment. -/
theorem Mechanism.toCoins_spec (M : Mechanism n k a b) {v : Fin n → ℝ} (hv : v ∈ box n a b) (i : Fin n) :
    M.toCoins.toMechanism.x v i = M.x v i ∧ M.toCoins.toMechanism.p v i = M.p v i :=
  ⟨M.served_prob hv i, by change ∫ _u, M.p v i ∂u01 = M.p v i; simp⟩

theorem Mechanism.toCoins_standard (M : Mechanism n k a b) :
    M.toCoins.toMechanism.IsStandard ↔ M.IsStandard :=
  forall₂_congr fun v hv => forall₂_congr fun i _ => by rw [(M.toCoins_spec hv i).1]

theorem Mechanism.toCoins_Rev (M : Mechanism n k a b) {F : Measure ℝ} (hF : IsLaw a b F) :
    Rev M.toCoins.toMechanism F = Rev M F := by
  haveI := hF.prob
  unfold Rev
  refine le_antisymm (eexp_mono_ae ?_) (eexp_mono_ae ?_) <;> filter_upwards [hF.ae_box (n := n)] with v hv
  · exact (Finset.sum_congr rfl fun i _ => (M.toCoins_spec hv i).2).le
  · exact (Finset.sum_congr rfl fun i _ => (M.toCoins_spec hv i).2).ge

theorem Mechanism.toCoins_worstLoss (M : Mechanism n k a b) :
    worstLoss lam M.toCoins.toMechanism = worstLoss lam M :=
  iSup_congr fun F => iSup_congr fun hF => by unfold loss; rw [M.toCoins_Rev hF]

theorem Mechanism.toCoins_worstRatio (M : Mechanism n k a b) :
    worstRatio M.toCoins.toMechanism = worstRatio M :=
  iInf_congr fun F => iInf_congr fun hF => by rw [M.toCoins_Rev hF.1]

/-- The minimax value over mechanisms with explicit coins equals the value over expected rules. -/
theorem value_coins {𝓒 : Set (Mechanism n k a b)} (h : ∀ M ∈ 𝓒, M.toCoins.toMechanism ∈ 𝓒) :
    ⨅ C : {C : CoinMechanism n k a b // C.toMechanism ∈ 𝓒}, worstLoss lam C.1.toMechanism = value lam 𝓒 := by
  refine le_antisymm (le_iInf₂ fun M hM => ?_) (le_iInf fun C => iInf₂_le (f := fun M _ => worstLoss lam M) _ C.2)
  rw [← M.toCoins_worstLoss]
  exact iInf_le (fun C : {C : CoinMechanism n k a b // C.toMechanism ∈ 𝓒} => worstLoss lam C.1.toMechanism) ⟨_, h M hM⟩

/-- The same for the ratio. -/
theorem ratio_coins {𝓒 : Set (Mechanism n k a b)} (h : ∀ M ∈ 𝓒, M.toCoins.toMechanism ∈ 𝓒) :
    ⨆ C : {C : CoinMechanism n k a b // C.toMechanism ∈ 𝓒}, worstRatio C.1.toMechanism = ratio 𝓒 := by
  refine le_antisymm (iSup_le fun C => le_iSup₂ (f := fun M _ => worstRatio M) _ C.2) (iSup₂_le fun M hM => ?_)
  rw [← M.toCoins_worstRatio]
  exact le_iSup (fun C : {C : CoinMechanism n k a b // C.toMechanism ∈ 𝓒} => worstRatio C.1.toMechanism) ⟨_, h M hM⟩

theorem univ_coins : ∀ M ∈ (univ : Set (Mechanism n k a b)), M.toCoins.toMechanism ∈ (univ : Set (Mechanism n k a b)) :=
  fun _ _ => Set.mem_univ _
theorem standard_coins : ∀ M ∈ standard n k a b, M.toCoins.toMechanism ∈ standard n k a b :=
  fun M hM => M.toCoins_standard.2 hM

end RMUA
