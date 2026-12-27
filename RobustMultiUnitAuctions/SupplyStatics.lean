import RobustMultiUnitAuctions.FullSupply2
import RobustMultiUnitAuctions.Theorem6
import RobustMultiUnitAuctions.OrderOfPlay

/-!
# Supply and competition (Propositions 3 and 5, Appendices A.4 and E.1)

A pair `(n,k)` with `k<n` is compared with the pair in which one unit is added or one buyer is removed. `StepRel` collects the three identities
(A-11) for the normalized averages `p=A/k`, `x=nqD/k` and `y=nqI/k`. The second pair may have as many units as buyers.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k n' k' m : ℕ} {a lam q μ : ℝ}

/-! ### One more unit or one fewer buyer -/

/-- The identities (A-11), multiplied by `m`. -/
structure StepRel (n k n' k' m : ℕ) : Prop where
  hk : 1 ≤ k
  hkn : k < n
  hk' : 1 ≤ k'
  hkn' : k' ≤ n'
  hm : 1 ≤ m
  p_step : ∀ q : ℝ, m * (A n' k' q / k') = m * (A n k q / k) - n * q * D n k q / k
  x_step : ∀ q : ℝ, 0 ≤ q → q < 1 → m * (n' * q * D n' k' q / k') = (m - 1 + h n k q) * (n * q * D n k q / k)
  y_step : ∀ q : ℝ, 0 < q → m * (n' * q * I n' k' q / k') = (m - 1) * (n * q * I n k q / k) + n * q * D n k q / k

theorem A_succ_k (q : ℝ) : A n (k + 1) q = A n k q + binE n (fun j => if k < j then 1 else 0) q := by
  unfold A
  rw [← binE_add]
  refine binE_congr (fun j _ => ?_) q
  by_cases h : k < j
  · rw [if_pos h, min_eq_right (by omega), min_eq_right h.le]; push_cast; ring
  · rw [if_neg h, min_eq_left (by omega), min_eq_left (by omega)]; ring

theorem A_succ_n (q : ℝ) : A (n + 1) k q = A n k q + q * D (n + 1) k q := by
  have h1 : D (n + 1) k q = binE n (fun j => ((min (j + 1) k : ℕ) : ℝ)) q - A n k q := by
    unfold D A
    rw [← binE_sub]
    refine binE_congr (fun j _ => ?_) q
    by_cases h : j < k
    · rw [if_pos h, min_eq_left (by omega), min_eq_left (by omega)]; push_cast; ring
    · rw [if_neg h, min_eq_right (by omega), min_eq_right (by omega)]; ring
  have h2 : A (n + 1) k q = q * binE n (fun j => ((min (j + 1) k : ℕ) : ℝ)) q + (1 - q) * A n k q := by
    unfold A; rw [binE_succ]
  rw [h2, h1]; ring

theorem I_add (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) {c : ℝ}
    (h : ∀ z : ℝ, 0 < z → D n' k' z / z = D n k z / z + dD n k z / c) : I n' k' q = I n k q + D n k q / c := by
  have hm := lt_min h0 one_pos
  have h1 : IntervalIntegrable (fun z => D n k z / z) volume q 1 := Ddiv_intervalIntegrable h0 one_pos
  have h2 : IntervalIntegrable (fun z => dD n k z / c) volume q 1 := (continuous_dD.div_const _).intervalIntegrable _ _
  unfold I
  rw [intervalIntegral.integral_congr (g := fun z => D n k z / z + dD n k z / c) fun z hz => h z (hm.trans_le hz.1),
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_div, integral_dD hk hkn]

/-- **(A-11), one more unit**: `m=k+1`. -/
theorem stepRel_unit (hk : 1 ≤ k) (hkn : k < n) : StepRel n k n (k + 1) (k + 1) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨hk, hkn, by omega, by omega, by omega, fun q => ?_, fun q h0 h1 => ?_, fun q h0 => ?_⟩
  · have h1 := A_succ_k (n := n) (k := k) q
    have h2 := A_sub_C (n := n) (k := k) q
    unfold C at h2
    push_cast; rw [h1]; field_simp; linear_combination -h2
  · have h2 := h_mul_D (n := n) hk h0 h1
    rw [D_succ_k hkn]; push_cast; field_simp; linear_combination -(n * q : ℝ) * h2
  · have h2 : I n (k + 1) q = I n k q + D n k q / k := I_add hk hkn h0 fun z hz => by
      have h3 := q_mul_dD hk hkn z
      rw [D_succ_k hkn]; field_simp; linear_combination -h3
    rw [h2]; push_cast; field_simp; ring

/-- **(A-11), one fewer buyer**: `m=n+1` is the original number of buyers. -/
theorem stepRel_buyer (hk : 1 ≤ k) (hkn : k ≤ n) : StepRel (n + 1) k n k (n + 1) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd : ∀ z : ℝ, dD (n + 1) k z = n * binP (n - 1) (k - 1) z := fun z => by unfold dD; simp
  have hD : ∀ z : ℝ, D n k z = D (n + 1) k z + z * dD (n + 1) k z / n := fun z => by
    rw [D_succ_n hk hkn, hd]; field_simp; ring
  refine ⟨hk, by omega, hk, hkn, by omega, fun q => ?_, fun q h0 h1 => ?_, fun q h0 => ?_⟩
  · rw [A_succ_n]; push_cast; field_simp; ring
  · have h2 := h_mul_D (n := n + 1) hk h0 h1
    have h3 := q_mul_dD hk (by omega : k < n + 1) q
    rw [hD]; push_cast; field_simp; linear_combination q * (h3 - h2)
  · have h2 : I n k q = I (n + 1) k q + D (n + 1) k q / n := I_add hk (by omega) h0 fun z hz => by
      rw [hD]; field_simp
    rw [h2]; push_cast; field_simp; ring

/-! ### The comparison lemma -/

/-- If `νf'(ν)=m(f(ν)-g(ν))` and `f(1)=0`, then an upper bound `K` on `g` gives the smaller bound `K(1-μ^m)` on `f(μ)`. -/
theorem step_bound {f g : ℝ → ℝ} {K : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1)
    (hf : ∀ ν : ℝ, 0 < ν → HasDerivAt f (m * (f ν - g ν) / ν) ν) (hf1 : f 1 = 0)
    (hg : ∀ ν ∈ Set.Ico μ 1, g ν ≤ K) : f μ ≤ K * (1 - μ ^ m) := by
  have hd : ∀ ν : ℝ, 0 < ν → HasDerivAt (fun ν => (f ν - K) / ν ^ m) (m * (K - g ν) / ν / ν ^ m) ν := fun ν h0 => by
    have hp : ν ^ m ≠ 0 := (pow_pos h0 m).ne'
    refine (((hf ν h0).sub_const K).div (hasDerivAt_pow m ν) hp).congr_deriv ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have : ν ^ m = ν ^ (m - 1) * ν := by rw [← pow_succ]; congr 1; omega
    have h1 := h0.ne'
    have h2 : ν ^ (m - 1) ≠ 0 := (pow_pos h0 _).ne'
    rw [this]; field_simp; ring
  have hmono : MonotoneOn (fun ν => (f ν - K) / ν ^ m) (Set.Icc μ 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun ν hν => (hd ν (hμ.trans_le hν.1)).continuousAt.continuousWithinAt)
      (fun ν hν => ?_) fun ν hν => ?_ <;> rw [interior_Icc] at hν
    · exact (hd ν (hμ.trans hν.1)).differentiableAt.differentiableWithinAt
    · have h0 := hμ.trans hν.1
      rw [(hd ν h0).deriv]
      have := sub_nonneg.2 (hg ν ⟨hν.1.le, hν.2⟩)
      positivity
  have h1 := hmono ⟨le_rfl, hμ1.le⟩ ⟨hμ1.le, le_rfl⟩ hμ1.le
  simp only [hf1, one_pow, div_one, zero_sub] at h1
  rw [div_le_iff₀ (pow_pos hμ m)] at h1
  linarith

namespace StepRel
variable (H : StepRel n k n' k' m)
include H

theorem k_pos : (0 : ℝ) < k := by exact_mod_cast H.hk
theorem k'_pos : (0 : ℝ) < k' := by exact_mod_cast H.hk'

/-- `μy'(μ)=m(y(μ)-ŷ(μ))`. -/
theorem hasDerivAt_y (h0 : 0 < q) : HasDerivAt (fun q => n * q * I n k q / k)
    (m * (n * q * I n k q / k - n' * q * I n' k' q / k') / q) q := by
  refine ((((hasDerivAt_id q).const_mul (n : ℝ)).mul (hasDerivAt_I h0)).div_const (k : ℝ)).congr_deriv ?_
  rw [mul_sub, H.y_step q h0]
  have := H.k_pos.ne'
  simp only [id]; field_simp; ring

/-- `μp'(μ)=m(p(μ)-p̂(μ))`. -/
theorem hasDerivAt_p (h0 : 0 < q) : HasDerivAt (fun q => A n k q / k) (m * (A n k q / k - A n' k' q / k') / q) q := by
  refine ((hasDerivAt_A q).div_const (k : ℝ)).congr_deriv ?_
  rw [mul_sub, H.p_step q]
  have := H.k_pos.ne'
  field_simp; ring

end StepRel

/-! ### The minimax value as a maximum of `Ψ` -/

theorem psi_le_value (hkn : k ≤ n) (ha0 : 0 ≤ a) (ha1 : a < 1) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    ((Psi n k lam a μ : ℝ) : EReal) ≤ value lam (univ : Set (Mechanism n k a 1)) := by
  have h1 : 0 < 1 - μ := sub_pos.2 hμ.2
  have ha : a ≤ erU μ (max (a - μ) 0 / (1 - μ)) := by rw [erU_floor hμ.1 hμ.2]; exact le_max_right _ _
  have hc1 : max (a - μ) 0 / (1 - μ) < 1 := by rw [div_lt_one h1]; exact max_lt (by linarith) h1
  refine le_iInf₂ fun M _ => (psi_le_loss M hkn ha0 hμ.1 hμ.2.le (by positivity) hc1 ha lam).trans ?_
  exact le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam M F) _ (isLaw_erLaw hμ.1 hμ.2.le hc1 ha)

/-- **The minimax value is the maximum of `Ψ` (Appendix A.4)**, for `k≤n`. -/
theorem value_eq_max (hk : 1 ≤ k) (hkn : k ≤ n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∃ μ ∈ Set.Ioo (0 : ℝ) 1, value lam (univ : Set (Mechanism n k a 1)) = ((Psi n k lam a μ : ℝ) : EReal) ∧
      ∀ ν ∈ Set.Ioo (0 : ℝ) 1, Psi n k lam a ν ≤ Psi n k lam a μ := by
  suffices h : ∃ μ ∈ Set.Ioo (0 : ℝ) 1, value lam (univ : Set (Mechanism n k a 1)) = ((Psi n k lam a μ : ℝ) : EReal) by
    obtain ⟨μ, hμ, e⟩ := h
    refine ⟨μ, hμ, e, fun ν hν => EReal.coe_le_coe_iff.1 ?_⟩
    rw [← e]; exact psi_le_value hkn ha0 ha1 hν
  rcases hkn.eq_or_lt with rfl | hkn
  · obtain ⟨h1, h2, h3, -⟩ := xFull_mem hlam ha1
    refine ⟨xFull lam a, ⟨h1, h2⟩, ?_⟩
    rw [(full_supply hk hlam ha0 ha1).2.2.2.2.2.2.2.1, ← psi_full hk hlam ha0 ha1]
    unfold Psi; rw [max_eq_right (sub_nonpos.2 h3), zero_div]
  · exact ⟨xOpt n k lam a, xOpt_mem hk hkn hlam ha1, by rw [value_univ hk hkn hlam ha0 ha1, Psi_xOpt hk hkn hlam]⟩

/-- `w=1-c`, the factor `min{(1-a)/(1-μ),1}`. -/
noncomputable def wS (a μ : ℝ) : ℝ := 1 - max (a - μ) 0 / (1 - μ)

theorem wS_pos (ha1 : a < 1) (hμ : μ < 1) : 0 < wS a μ := by
  have h1 : 0 < 1 - μ := sub_pos.2 hμ
  unfold wS; rw [sub_pos, div_lt_one h1]; exact max_lt (by linarith) h1

theorem wS_mono (ha1 : a < 1) {ν : ℝ} (h : μ ≤ ν) (hν : ν < 1) : wS a μ ≤ wS a ν := by
  have h1 : 0 < 1 - ν := sub_pos.2 hν
  have h2 : 0 < 1 - μ := by linarith
  unfold wS
  refine sub_le_sub_left ?_ 1
  rw [div_le_div_iff₀ h1 h2]
  rcases le_total a ν with h3 | h3
  · rw [max_eq_right (sub_nonpos.2 h3), zero_mul]; positivity
  · rw [max_eq_left (sub_nonneg.2 h3), max_eq_left (by linarith)]; nlinarith

theorem Psi_eq (hk : 1 ≤ k) : Psi n k lam a μ =
    k * (wS a μ * ((1 - lam) * (1 - A n k μ / k) + lam * (n * μ * I n k μ / k)) - (1 - lam)) := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold Psi psi wS W; field_simp; ring

namespace StepRel
variable (H : StepRel n k n' k' m)
include H

/-- **The minimax regret (Appendix A.4)**: the regret per unit is strictly smaller in the original pair. -/
theorem regret_lt (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∃ V V' : ℝ, value 1 (univ : Set (Mechanism n k a 1)) = (V : EReal) ∧ value 1 (univ : Set (Mechanism n' k' a 1)) = (V' : EReal) ∧
      0 < V' ∧ V / k < V' / k' := by
  obtain ⟨μ, hμ, e, -⟩ := value_eq_max (n := n) H.hk H.hkn.le one_pos ha0 ha1
  obtain ⟨μ', hμ', e', hmax⟩ := value_eq_max (n := n') H.hk' H.hkn' one_pos ha0 ha1
  have hP : ∀ {n k : ℕ}, 1 ≤ k → ∀ ν, Psi n k 1 a ν = k * (wS a ν * (n * ν * I n k ν / k)) := fun hk ν => by
    rw [Psi_eq hk]; ring
  have hk0 := H.k_pos
  have hk0' := H.k'_pos
  refine ⟨_, _, e, e', ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (hmax (1 / 2) ⟨by norm_num, by norm_num⟩)
    rw [hP H.hk']
    have h1 := wS_pos (μ := 1 / 2) ha1 (by norm_num)
    have h2 := I_pos (n := n') H.hk' (q := 1 / 2) (by norm_num) (by norm_num)
    have h3 : (0 : ℝ) < n' := by exact_mod_cast H.hk'.trans H.hkn'
    positivity
  · set V' := Psi n' k' 1 a μ' with hV'
    have hV0 : 0 < V' := by
      refine lt_of_lt_of_le ?_ (hmax μ hμ)
      rw [hP H.hk']
      have h1 := wS_pos (μ := μ) ha1 hμ.2
      have h2 := I_pos (n := n') H.hk' hμ.1 hμ.2
      have h3 : (0 : ℝ) < n' := by exact_mod_cast H.hk'.trans H.hkn'
      have := hμ.1
      positivity
    have hw := wS_pos ha1 hμ.2
    have hb := step_bound (m := m) (f := fun q => n * q * I n k q / k) (g := fun q => n' * q * I n' k' q / k')
      (K := V' / k' / wS a μ) hμ.1 hμ.2 (fun ν hν => H.hasDerivAt_y hν) (by simp [I_one]) fun ν hν => by
        have h1 := hmax ν ⟨hμ.1.trans_le hν.1, hν.2⟩
        rw [hP H.hk'] at h1
        have h2 := wS_mono ha1 hν.1 hν.2
        have h3 := wS_pos ha1 hν.2
        have h4 : n' * ν * I n' k' ν / k' ≤ V' / k' / wS a ν := by
          rw [le_div_iff₀ h3, le_div_iff₀ hk0']; linarith
        exact h4.trans (div_le_div_of_nonneg_left (by positivity) hw h2)
    have hpow : 0 < μ ^ m := pow_pos hμ.1 m
    rw [hP H.hk, mul_div_cancel_left₀ _ hk0.ne']
    calc _ ≤ wS a μ * (V' / k' / wS a μ * (1 - μ ^ m)) := mul_le_mul_of_nonneg_left hb hw.le
      _ = V' / k' * (1 - μ ^ m) := by field_simp
      _ < V' / k' := mul_lt_of_lt_one_right (by positivity) (by linarith)

/-- **The ratio (Appendix E.1)**: the original pair guarantees a strictly larger ratio. -/
theorem ratio_lt (ha0 : 0 < a) (ha1 : a < 1) :
    ratio (univ : Set (Mechanism n' k' a 1)) < ratio (univ : Set (Mechanism n k a 1)) := by
  have hpos : 0 < value 1 (univ : Set (Mechanism n' k' a 1)) := by
    obtain ⟨V, V', -, e, h, -⟩ := H.regret_lt ha0.le ha1
    rw [e]; exact_mod_cast h
  obtain ⟨l, hl, hz, hr, -⟩ := ratio_zero (𝓒 := (univ : Set (Mechanism n' k' a 1))) ha0 ha1.le H.hk' H.hkn' (subset_univ _) hpos
  obtain ⟨μ', hμ', e', hmax⟩ := value_eq_max (n := n') H.hk' H.hkn' hl.1 ha0.le ha1
  obtain ⟨μ, hμ, e, -⟩ := value_eq_max (n := n) H.hk H.hkn.le hl.1 ha0.le ha1
  rw [hz, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at e'
  rw [hr]
  refine lt_ratio_of_neg ha0 H.hk H.hkn.le _ ha1.le ?_
  rw [e, ← EReal.coe_zero, EReal.coe_lt_coe_iff, Psi_eq H.hk]
  have hk0' := H.k'_pos
  have hl1 : 0 < 1 - l := sub_pos.2 hl.2
  have hw := wS_pos ha1 hμ.2
  have hb := step_bound (m := m) (f := fun q => (1 - l) * (1 - A n k q / k) + l * (n * q * I n k q / k))
    (g := fun q => (1 - l) * (1 - A n' k' q / k') + l * (n' * q * I n' k' q / k')) (K := (1 - l) / wS a μ) hμ.1 hμ.2
    (fun ν hν => ((((H.hasDerivAt_p hν).const_sub 1).const_mul (1 - l)).add ((H.hasDerivAt_y hν).const_mul l)).congr_deriv (by ring))
    (by beta_reduce; rw [A_one H.hkn.le, I_one, div_self H.k_pos.ne']; ring) fun ν hν => by
      have h1 := hmax ν ⟨hμ.1.trans_le hν.1, hν.2⟩
      rw [← e', Psi_eq H.hk'] at h1
      have h1' := nonpos_of_mul_nonpos_right h1 hk0'
      have h2 := wS_mono ha1 hν.1 hν.2
      have h3 := wS_pos ha1 hν.2
      have h4 : (1 - l) * (1 - A n' k' ν / k') + l * (n' * ν * I n' k' ν / k') ≤ (1 - l) / wS a ν := by
        rw [le_div_iff₀ h3]; linarith
      exact h4.trans (div_le_div_of_nonneg_left hl1.le hw h2)
  have hpow : 0 < μ ^ m := pow_pos hμ.1 m
  refine mul_neg_of_pos_of_neg H.k_pos ?_
  have h5 := mul_le_mul_of_nonneg_left hb hw.le
  have h6 : wS a μ * ((1 - l) / wS a μ * (1 - μ ^ m)) = (1 - l) * (1 - μ ^ m) := by field_simp
  rw [h6] at h5
  have h7 := mul_pos hl1 hpow
  beta_reduce at h5
  linarith

end StepRel

/-! ### The cutoff `τ` -/

open Classical in
/-- The cutoff `τ` of Theorem 6: the unique solution of `A/W=J/(I-L)` in `(0,1)` for `k<n`. -/
noncomputable def tauCut (n k : ℕ) : ℝ :=
  if h : ∃ τ, τ ∈ Set.Ioo (0 : ℝ) 1 ∧ alphaZero n k τ = LamP n k τ then h.choose else 0

theorem tauCut_spec (hk : 1 ≤ k) (hkn : k < n) :
    tauCut n k ∈ Set.Ioo (0 : ℝ) 1 ∧ alphaZero n k (tauCut n k) = LamP n k (tauCut n k) := by
  have h := (existsUnique_tau hk hkn).exists
  unfold tauCut; rw [dif_pos h]; exact h.choose_spec

theorem tauCut_unique (hk : 1 ≤ k) (hkn : k < n) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (h : alphaZero n k τ = LamP n k τ) :
    τ = tauCut n k := (existsUnique_tau hk hkn).unique ⟨hτ, h⟩ (tauCut_spec hk hkn)

theorem Sf_tauCut (hk : 1 ≤ k) (hkn : k < n) : Sf n k (tauCut n k) = 0 ∧
    (∀ q ∈ Set.Ioo 0 (tauCut n k), 0 < Sf n k q) ∧ ∀ q ∈ Set.Ioo (tauCut n k) 1, Sf n k q < 0 := by
  obtain ⟨σ, hσ, h0, h1, h2⟩ := Sf_crossing hk hkn
  obtain ⟨c, -, e⟩ := alphaZero_sub_LamP hk hkn hσ
  rw [h0, mul_zero, sub_eq_zero] at e
  rw [← tauCut_unique hk hkn hσ e]; exact ⟨h0, h1, h2⟩

/-- At `τ`, `Ah-C<kϱ`: the function `S` crosses zero from above. -/
theorem Uy_tauCut (hk : 1 ≤ k) (hkn : k < n) : Uy n k (tauCut n k) < k := by
  obtain ⟨hτ, -⟩ := tauCut_spec hk hkn
  obtain ⟨h0, -, h2⟩ := Sf_tauCut hk hkn
  have hR : Rf n k (tauCut n k) ≤ 0 := by
    by_contra hcon
    obtain ⟨c, hc, ha⟩ := Sf_deriv_sign hk hkn hτ.1 hτ.2
    obtain ⟨z, hz, h3⟩ := exists_gt_right ha (mul_pos hc (not_le.1 hcon)) hτ.2
    rw [h0] at h3; exact absurd h3 (h2 z hz).not_gt
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hω : 0 ≤ omg n k (tauCut n k) := div_nonneg (mul_nonneg hτ.1.le (sub_nonneg.2 (A_le hτ.1.le hτ.2.le)))
    (A_nonneg hτ.1.le hτ.2.le)
  have : 0 < k / (1 + omg n k (tauCut n k)) := by positivity
  unfold Rf at hR; linarith

/-- **The cutoff `τ` (Appendix E.1)** is strictly larger in the second pair. -/
theorem StepRel.tau_lt (H : StepRel n k n' k' m) (hlt : k' < n') : tauCut n k < tauCut n' k' := by
  obtain ⟨hτ, -⟩ := tauCut_spec H.hk H.hkn
  obtain ⟨hτ', -⟩ := tauCut_spec H.hk' hlt
  have h0 := (Sf_tauCut H.hk H.hkn).1
  have hU := Uy_tauCut H.hk H.hkn
  suffices hS : 0 < Sf n' k' (tauCut n k) by
    obtain ⟨g0, -, g2⟩ := Sf_tauCut H.hk' hlt
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with e | e
    · rw [← e, g0] at hS; exact lt_irrefl _ hS
    · exact absurd hS (g2 _ ⟨e, hτ.2⟩).not_gt
  set q := tauCut n k
  have hk0 := H.k_pos
  have hk0' := H.k'_pos
  have hq0 := hτ.1
  have h1q : 0 < 1 - q := sub_pos.2 hτ.2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast H.hk.trans H.hkn.le
  have hn0' : (0 : ℝ) < n' := by exact_mod_cast H.hk'.trans H.hkn'
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast H.hm
  have hT := Tf_pos H.hk H.hkn hτ.1 hτ.2
  have hT' := Tf_pos H.hk' hlt hτ.1 hτ.2
  have hD := D_pos (n := n) H.hk hτ.1.le hτ.2
  set ρ := q / (1 - q) with hρ
  have hρ0 : 0 < ρ := div_pos hq0 h1q
  -- normalized quantities
  set p := A n k q / k with hp
  set x := n * q * D n k q / k with hx
  set y := n * q * I n k q / k with hy
  set r := Tf n k q / k with hr
  set p' := A n' k' q / k' with hp'
  set x' := n' * q * D n' k' q / k' with hx'
  set y' := n' * q * I n' k' q / k' with hy'
  set r' := Tf n' k' q / k' with hr'
  have hx0 : 0 < x := by positivity
  have hr0 : 0 < r := by positivity
  have er : r = p - x + ρ := by
    have := A_sub_C (n := n) (k := k) q
    rw [hr, hp, hx, Tf, ← hρ]; field_simp; linarith
  have er' : r' = p' - x' + ρ := by
    have := A_sub_C (n := n') (k := k') q
    rw [hr', hp', hx', Tf, ← hρ]; field_simp; linarith
  have e1 : m * p' = m * p - x := H.p_step q
  have e2 : m * x' = (m - 1 + h n k q) * x := H.x_step q hτ.1.le hτ.2
  have e3 : m * y' = (m - 1) * y + x := H.y_step q hτ.1
  have e0 : r * y = p * x := by
    have h2 : I n k q * Tf n k q = D n k q * A n k q := by
      have := h0; unfold Sf at this; field_simp at this; linarith
    rw [hr, hy, hp, hx]; field_simp; linear_combination h2
  have hhp : h n k q * p < r := by
    have h2 : Uy n k q * ρ = A n k q * h n k q - C n k q := by unfold Uy; rw [hρ]; field_simp
    have h3 := mul_lt_mul_of_pos_right hU hρ0
    rw [h2] at h3
    rw [hp, hr, Tf, ← hρ, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (by linarith) hk0
  have hm1 : (0 : ℝ) < m := by linarith
  have key : r * (m * m * (r' * y' - p' * x')) = x * (m * r + (m - 1) * x) * (r - h n k q * p) := by
    have e4 : m * r' = m * r - h n k q * x := by rw [er, er']; linear_combination e1 - e2
    have e5 : m * m * (r' * y' - p' * x') = (m * r') * (m * y') - (m * p') * (m * x') := by ring
    rw [e5, e4, e3, e1, e2]
    linear_combination ((m * r - h n k q * x) * (m - 1)) * e0
  have hpos : 0 < r' * y' - p' * x' := by
    have h2 : 0 < x * (m * r + (m - 1) * x) * (r - h n k q * p) := by
      have : 0 ≤ (m - 1) * x := mul_nonneg (by linarith) hx0.le
      have h3 : 0 < m * r := mul_pos hm1 hr0
      exact mul_pos (mul_pos hx0 (by linarith)) (sub_pos.2 hhp)
    rw [← key] at h2
    exact (mul_pos_iff_of_pos_left (mul_pos hm1 hm1)).1 ((mul_pos_iff_of_pos_left hr0).1 h2)
  have eS : r' * y' - p' * x' = n' * q * Tf n' k' q / k' ^ 2 * Sf n' k' q := by
    rw [hr', hy', hp', hx']; unfold Sf; field_simp
  rw [eS] at hpos
  exact (mul_pos_iff_of_pos_left (by positivity)).1 hpos

end RMUA
