import RobustMultiUnitAuctions.SupplyStatics
import RobustMultiUnitAuctions.Table3

/-!
# Propositions 3 and 5 as printed, and the text after Theorem 6

The adjacent steps of `SupplyStatics.lean` are chained to arbitrary pairs `k<k'` and `n<n'`.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology RatEval

variable {n k n' k' : ℕ} {a lam : ℝ}

/-- A relation between adjacent numbers of units holds between any two. -/
theorem chain_k {R : ℕ → ℕ → Prop} (htr : ∀ i j l, R i j → R j l → R i l) {N : ℕ}
    (h : ∀ k, 1 ≤ k → k < N → R k (k + 1)) (hk : 1 ≤ k) (hkk : k < k') (hN : k' ≤ N) : R k k' := by
  induction k', hkk using Nat.le_induction with
  | base => exact h k hk (by omega)
  | succ m hm ih => exact htr _ _ _ (ih (by omega)) (h m (by have := Nat.succ_le_iff.1 hm; omega) (by omega))

/-- A relation between adjacent numbers of buyers holds between any two. -/
theorem chain_n {R : ℕ → ℕ → Prop} (htr : ∀ i j l, R i j → R j l → R i l) {N : ℕ}
    (h : ∀ n, N ≤ n → R n (n + 1)) (hN : N ≤ n) (hnn : n < n') : R n n' := by
  induction n', hnn using Nat.le_induction with
  | base => exact h n hN
  | succ m hm ih => exact htr _ _ _ ih (h m (by have := Nat.succ_le_iff.1 hm; omega))

/-- **Proposition 3(i), and the regret per unit (Section 3.4).** For `0≤a<1` and `k≤n`, the minimax regret increases strictly
with the number of units and decreases strictly with the number of buyers. The regret per unit also increases strictly with the number of units.
Steps that end at `k=n` are included. All these values are real and positive. -/
theorem proposition3_i (h0 : 0 ≤ a) (h1 : a < 1) :
    (∀ n k, 1 ≤ k → k ≤ n → ∃ V : ℝ, 0 < V ∧ value 1 (univ : Set (Mechanism n k a 1)) = (V : EReal)) ∧
    (∀ n k k', 1 ≤ k → k < k' → k' ≤ n →
      value 1 (univ : Set (Mechanism n k a 1)) < value 1 (univ : Set (Mechanism n k' a 1))) ∧
    (∀ n k k', 1 ≤ k → k < k' → k' ≤ n → value 1 (univ : Set (Mechanism n k a 1)) / ((k : ℝ) : EReal) <
      value 1 (univ : Set (Mechanism n k' a 1)) / ((k' : ℝ) : EReal)) ∧
    ∀ n n' k, 1 ≤ k → k ≤ n → n < n' →
      value 1 (univ : Set (Mechanism n' k a 1)) < value 1 (univ : Set (Mechanism n k a 1)) := by
  have hpos : ∀ n k, 1 ≤ k → k ≤ n → ∃ V : ℝ, 0 < V ∧ value 1 (univ : Set (Mechanism n k a 1)) = (V : EReal) := fun n k hk hkn => by
    obtain ⟨_, V, -, e, h, -⟩ := (stepRel_buyer hk hkn).regret_lt h0 h1
    exact ⟨V, h, e⟩
  have hunit : ∀ n k, 1 ≤ k → k < n → value 1 (univ : Set (Mechanism n k a 1)) / ((k : ℝ) : EReal) <
      value 1 (univ : Set (Mechanism n (k + 1) a 1)) / (((k + 1 : ℕ) : ℝ) : EReal) := fun n k hk hkn => by
    obtain ⟨V, V', e, e', -, h⟩ := (stepRel_unit hk hkn).regret_lt h0 h1
    rw [e, e', ← EReal.coe_div, ← EReal.coe_div, EReal.coe_lt_coe_iff]; exact h
  have hper : ∀ n k k', 1 ≤ k → k < k' → k' ≤ n → value 1 (univ : Set (Mechanism n k a 1)) / ((k : ℝ) : EReal) <
      value 1 (univ : Set (Mechanism n k' a 1)) / ((k' : ℝ) : EReal) := fun n k k' hk hkk hkn =>
    chain_k (R := fun k k' => value 1 (univ : Set (Mechanism n k a 1)) / ((k : ℝ) : EReal) <
      value 1 (univ : Set (Mechanism n k' a 1)) / ((k' : ℝ) : EReal)) (fun _ _ _ => lt_trans) (hunit n) hk hkk hkn
  refine ⟨hpos, fun n k k' hk hkk hkn => ?_, hper, fun n n' k hk hkn hnn => ?_⟩
  · obtain ⟨V, hV, e⟩ := hpos n k hk (by omega)
    obtain ⟨V', hV', e'⟩ := hpos n k' (by omega) hkn
    have h := hper n k k' hk hkk hkn
    rw [e, e', ← EReal.coe_div, ← EReal.coe_div, EReal.coe_lt_coe_iff] at h
    rw [e, e', EReal.coe_lt_coe_iff]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hkk' : (k : ℝ) < k' := by exact_mod_cast hkk
    rw [div_lt_div_iff₀ hk0 (hk0.trans hkk')] at h
    by_contra hcon
    have := mul_lt_mul_of_pos_left hkk' hV
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hk0.le
    linarith
  · refine chain_n (R := fun n n' => value 1 (univ : Set (Mechanism n' k a 1)) < value 1 (univ : Set (Mechanism n k a 1)))
      (fun _ _ _ h h' => h'.trans h) (fun n hkn => ?_) hkn hnn
    obtain ⟨V, V', e, e', -, h⟩ := (stepRel_buyer hk hkn).regret_lt h0 h1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [e, e', EReal.coe_lt_coe_iff]; exact (div_lt_div_iff_of_pos_right hk0).1 h

/-- **Proposition 3(ii).** For `k<n` and every weight, both cutoffs increase strictly with the number of units and with the weight and
decrease strictly with the number of buyers. -/
theorem proposition3_ii :
    (∀ (lam : ℝ) (n k k' : ℕ), 0 < lam → 1 ≤ k → k < k' → k' < n → aLow n k lam < aLow n k' lam ∧ aHigh n k lam < aHigh n k' lam) ∧
    (∀ (lam : ℝ) (n n' k : ℕ), 0 < lam → 1 ≤ k → k < n → n < n' → aLow n' k lam < aLow n k lam ∧ aHigh n' k lam < aHigh n k lam) ∧
    ∀ (lam lam' : ℝ) (n k : ℕ), 0 < lam → lam < lam' → 1 ≤ k → k < n → aLow n k lam < aLow n k lam' ∧ aHigh n k lam < aHigh n k lam' := by
  refine ⟨fun lam n k k' hl hk hkk hkn => ?_, fun lam n n' k hl hk hkn hnn => ?_, fun lam lam' n k hl hll hk hkn => prop3_lam hk hkn hl hll⟩
  · exact chain_k (R := fun k k' => aLow n k lam < aLow n k' lam ∧ aHigh n k lam < aHigh n k' lam)
      (fun _ _ _ h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩) (N := n - 1) (fun k hk h => prop3_k hk (by omega) hl) hk hkk (by omega)
  · exact chain_n (R := fun n n' => aLow n' k lam < aLow n k lam ∧ aHigh n' k lam < aHigh n k lam)
      (fun _ _ _ h h' => ⟨h'.1.trans h.1, h'.2.trans h.2⟩) (N := k + 1) (fun n h => prop3_n hk (by omega) hl) (by omega) hnn

/-- **Proposition 5(i).** For `0<a<1` and `k≤n`, the maximin ratio decreases strictly with the number of units and increases
strictly with the number of buyers. Steps that end at `k=n` are included. -/
theorem proposition5_i (h0 : 0 < a) (h1 : a < 1) :
    (∀ n k k', 1 ≤ k → k < k' → k' ≤ n → ratio (univ : Set (Mechanism n k' a 1)) < ratio (univ : Set (Mechanism n k a 1))) ∧
    ∀ n n' k, 1 ≤ k → k ≤ n → n < n' → ratio (univ : Set (Mechanism n k a 1)) < ratio (univ : Set (Mechanism n' k a 1)) := by
  refine ⟨fun n k k' hk hkk hkn => ?_, fun n n' k hk hkn hnn => ?_⟩
  · exact chain_k (R := fun k k' => ratio (univ : Set (Mechanism n k' a 1)) < ratio (univ : Set (Mechanism n k a 1)))
      (fun _ _ _ h h' => h'.trans h) (fun k hk h => (stepRel_unit hk h).ratio_lt h0 h1) hk hkk hkn
  · exact chain_n (R := fun n n' => ratio (univ : Set (Mechanism n k a 1)) < ratio (univ : Set (Mechanism n' k a 1)))
      (fun _ _ _ => lt_trans) (fun n h => (stepRel_buyer hk h).ratio_lt h0 h1) hkn hnn

/-- **Proposition 5(ii).** For `k<n`, the cutoff `τ` increases strictly with the number of units and decreases strictly with the
number of buyers. -/
theorem proposition5_ii :
    (∀ n k k', 1 ≤ k → k < k' → k' < n → tauCut n k < tauCut n k') ∧ ∀ n n' k, 1 ≤ k → k < n → n < n' → tauCut n' k < tauCut n k := by
  refine ⟨fun n k k' hk hkk hkn => ?_, fun n n' k hk hkn hnn => ?_⟩
  · exact chain_k (R := fun k k' => tauCut n k < tauCut n k') (fun _ _ _ => lt_trans) (N := n - 1)
      (fun k hk h => (stepRel_unit hk (by omega)).tau_lt (by omega)) hk hkk (by omega)
  · exact chain_n (R := fun n n' => tauCut n' k < tauCut n k) (fun _ _ _ h h' => h'.trans h) (N := k + 1)
      (fun n h => (stepRel_buyer hk (by omega)).tau_lt (by omega)) (by omega) hnn

/-- **Theorem 6 as printed.** The cutoff `τ=tauCut n k` lies in `(0,1)` and depends only on `n` and `k`. For every `0<a<1`, the auction
and the distribution of Theorem 1 at the weight `λ=α` form a saddle point for the ratio; the auction uses both formats if `a<τ` and only pooling if
`a≥τ`; and `α` is strictly larger than the ratio of the best standard mechanism. For `a≤τ`, the distribution is the equal-revenue distribution that
starts at `a`, and `α=A(a)/W(a)`. -/
theorem theorem6_printed (hk : 1 ≤ k) (hkn : k < n) : tauCut n k ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ (a : ℝ) (h0 : 0 < a) (h1 : a < 1), ∃ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1),
      ratio (univ : Set (Mechanism n k a 1)) = ((α : ℝ) : EReal) ∧ value α (univ : Set (Mechanism n k a 1)) = 0 ∧
      (∀ {S : Set ℝ} (hS : FormatRule n k α (xOpt n k α a) (cOpt n k α a) S),
        let ℓ := thrLottery (thrHyp_opt (a := a) hk hkn hα.1 h1) hS
        let M := (Mstar hk hkn hα.1 h0.le h1 hS).toMechanism
        let F := Fstar n k α a
        IsLaw a 1 F ∧ Rev M F / ((Bench n k F : ℝ) : EReal) = ((α : ℝ) : EReal) ∧
        (∀ F' ∈ Laws a 1, ((α : ℝ) : EReal) ≤ Rev M F' / ((Bench n k F' : ℝ) : EReal)) ∧
        (∀ M' : Mechanism n k a 1, Rev M' F / ((Bench n k F : ℝ) : EReal) ≤ ((α : ℝ) : EReal)) ∧
        (a < tauCut n k → ℓ.KV ≠ 0 ∧ ℓ.KP ≠ 0) ∧ (tauCut n k ≤ a → ℓ.KV = 0)) ∧
      ratio (standard n k a 1) < ((α : ℝ) : EReal) ∧
      (a ≤ tauCut n k → Fstar n k α a = erLaw a 0 ∧ α = A n k a / W n k a) := by
  obtain ⟨τ, hτ, e, -, H⟩ := theorem6 hk hkn
  obtain rfl := tauCut_unique hk hkn hτ e
  refine ⟨hτ, fun a h0 h1 => ?_⟩
  obtain ⟨α, hα, r1, r2, r5, -, r6, r3, r4, -⟩ := H a h0 h1
  refine ⟨α, hα, r1, r2, fun {S} hS => ?_, r4, fun h => ⟨?_, r5 h⟩⟩
  swap
  · unfold Fstar
    rcases (r6.2.1.1 h).eq_or_lt with e | e
    · obtain ⟨e1, -, e2⟩ := table_high (a := a) hk hkn hα.1 e.ge
      rw [e1, e2, ← e, sub_self, zero_div]
    · obtain ⟨e1, -, e2⟩ := table_mid (n := n) (k := k) (lam := α) r6.1 e
      rw [e1, e2]
  obtain ⟨-, s1, s2, s3, s4, s5, s6⟩ := r3 hS
  exact ⟨s1, s2, s3, s4, s5, s6⟩

/-- **The text after Theorem 6**: `τ` is always lower than the cutoff `a̅` for regret (`λ=1`). -/
theorem tauCut_lt_aHigh (hk : 1 ≤ k) (hkn : k < n) : tauCut n k < aHigh n k 1 := by
  obtain ⟨hτ, e⟩ := tauCut_spec hk hkn
  rw [← (LamP_strictMono hk hkn).lt_iff_lt hτ (aHigh_spec hk hkn one_pos).1, LamP_aHigh hk hkn one_pos, ← e]
  exact (alphaZero_mem hk hkn hτ).2

/-- **The text after Theorem 6**: with eight buyers, `τ` is below `0.01` for one or two units and about `0.48` for seven. -/
theorem tauCut_eight : tauCut 8 1 < 0.01 ∧ tauCut 8 2 < 0.01 ∧ |tauCut 8 7 - 0.48| < 0.005 := by
  obtain ⟨h1, e1⟩ := tauCut_spec (n := 8) (k := 1) (by norm_num) (by norm_num)
  obtain ⟨h2, e2⟩ := tauCut_spec (n := 8) (k := 2) (by norm_num) (by norm_num)
  obtain ⟨h7, e7⟩ := tauCut_spec (n := 8) (k := 7) (by norm_num) (by norm_num)
  have t1 := tau_lt (n := 8) (k := 1) (x := 1/100) (by norm_num) (by norm_num) 6 h1 e1 (by decide +kernel)
  have t2 := tau_lt (n := 8) (k := 2) (x := 1/100) (by norm_num) (by norm_num) 6 h2 e2 (by decide +kernel)
  have t3 := lt_tau (n := 8) (k := 7) (x := 476/1000) (by norm_num) (by norm_num) 1 h7 e7 (by decide +kernel)
  have t4 := tau_lt (n := 8) (k := 7) (x := 484/1000) (by norm_num) (by norm_num) 1 h7 e7 (by decide +kernel)
  norm_num at t1 t2 t3 t4
  refine ⟨by norm_num; exact t1, by norm_num; exact t2, ?_⟩
  rw [abs_lt]; constructor <;> linarith

/-- **The text after Theorem 6, the setting of Figure 2** (three buyers, two units, `a=0.3`): the ratio-optimal auction only pools, whereas the
regret-optimal auction uses both formats. Here `α` is the maximin ratio. -/
theorem ratio_pools_regret_mixes :
    |tauCut 3 2 - 0.212| < 0.0005 ∧ |aHigh 3 2 1 - 0.3905| < 0.00005 ∧
    (∃ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1), ratio (univ : Set (Mechanism 3 2 (3 / 10) 1)) = ((α : ℝ) : EReal) ∧
      ∀ {S : Set ℝ} (hS : FormatRule 3 2 α (xOpt 3 2 α (3 / 10)) (cOpt 3 2 α (3 / 10)) S),
        (thrLottery (thrHyp_opt (n := 3) (k := 2) (a := 3 / 10) (by norm_num) (by norm_num) hα.1 (by norm_num)) hS).KV = 0) ∧
    ∀ {S : Set ℝ} (hS : FormatRule 3 2 1 (xOpt 3 2 1 (3 / 10)) (cOpt 3 2 1 (3 / 10)) S),
      let ℓ := thrLottery (thrHyp_opt (n := 3) (k := 2) (a := 3 / 10) (by norm_num) (by norm_num) one_pos (by norm_num)) hS
      ℓ.KV ≠ 0 ∧ ℓ.KP ≠ 0 := by
  obtain ⟨hτ, e⟩ := tauCut_spec (n := 3) (k := 2) (by norm_num) (by norm_num)
  have hv := tau_values.2.2.2.2.2 _ hτ e
  obtain ⟨c1, c2, -⟩ := running_example
  refine ⟨hv, c2, ?_, fun {S} hS => ?_⟩
  · obtain ⟨α, hα, r1, -, r3, -⟩ := (theorem6_printed (n := 3) (k := 2) (by norm_num) (by norm_num)).2 (3 / 10) (by norm_num) (by norm_num)
    exact ⟨α, hα, r1, fun {S} hS => (r3 hS).2.2.2.2.2 (by linarith [(abs_lt.1 hv).2])⟩
  · exact ((theorem1_formats (n := 3) (k := 2) (by norm_num) (by norm_num) one_pos (by norm_num) hS).2.2
      (by linarith [(abs_lt.1 c1).2]) (by linarith [(abs_lt.1 c2).1])).2

/-- **The conclusion after Proposition 4.** For `a>a̲` standard mechanisms have no saddle point: no standard mechanism and
distribution are best responses to each other. For `a≤a̲` there is one. -/
theorem no_saddle_point (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (h0 : 0 ≤ a) (h1 : a < 1) :
    (∃ M ∈ standard n k a 1, ∃ F ∈ Laws a 1, (∀ F' ∈ Laws a 1, loss lam M F' ≤ loss lam M F) ∧
      ∀ M' ∈ standard n k a 1, loss lam M F ≤ loss lam M' F) ↔ a ≤ aLow n k lam := by
  constructor
  · rintro ⟨M, hM, F, hF, hN, hS⟩
    by_contra hcon
    refine absurd ((proposition4 hk hkn hlam h0 h1).1 (not_le.1 hcon)) (not_lt.2 ?_)
    calc value lam (standard n k a 1) ≤ worstLoss lam M := iInf₂_le M hM
      _ ≤ loss lam M F := iSup₂_le hN
      _ ≤ ⨅ M' ∈ standard n k a 1, loss lam M' F := le_iInf₂ hS
      _ ≤ _ := le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => ⨅ M' ∈ standard n k a 1, loss lam M' F) F hF
  · intro h
    obtain ⟨S, hS⟩ := exists_formatRule (a := a) hk hkn hlam h1
    have t1 := theorem1 hk hkn hlam h0 h1 hS
    have hKP := (theorem1_formats hk hkn hlam h1 hS).1 h
    refine ⟨(Mstar hk hkn hlam h0 h1 hS).toMechanism, randReserve_subset hk ⟨h0, h1.le, hkn.le, _, hKP, rfl⟩, Fstar n k lam a,
      (theorem1_law hk hkn hlam h1).1, fun F' hF' => ?_, fun M' _ => ?_⟩
    · rw [t1.2.1]; exact t1.2.2.1 F' hF'
    · rw [t1.2.1]; exact t1.2.2.2.2.1 M'

/-- **The text after Proposition 4.** For `a>a̲`, whatever distribution Nature chooses, some standard mechanism has a loss below `V_S` against it. -/
theorem known_law_better (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (h0 : 0 ≤ a) (h1 : a < 1) (h : aLow n k lam < a) :
    ∀ F ∈ Laws a 1, ∃ M ∈ standard n k a 1, loss lam M F < value lam (standard n k a 1) := fun F hF => by
  have h2 : ⨅ M ∈ standard n k a 1, loss lam M F < value lam (standard n k a 1) :=
    lt_of_le_of_lt (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => ⨅ M ∈ standard n k a 1, loss lam M F) F hF)
      ((proposition4 hk hkn hlam h0 h1).1 h)
  simpa only [iInf_lt_iff, exists_prop] using h2

end RMUA
