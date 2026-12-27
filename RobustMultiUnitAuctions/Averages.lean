import RobustMultiUnitAuctions.Binomial

/-!
# The primitives of Section 4.1 and Lemma 2

All functions depend on the number of buyers `n`, the supply `k`, and a quantile `q`.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

/-- `A(q)=E min(Y,k)`, `Y ~ Bin(n,q)`. -/
noncomputable def A (n k : ℕ) (q : ℝ) : ℝ := binE n (fun j => ((min j k : ℕ) : ℝ)) q
/-- `D(q)=P(Z<k)`, `Z ~ Bin(n-1,q)`. -/
noncomputable def D (n k : ℕ) (q : ℝ) : ℝ := binE (n - 1) (fun j => if j < k then 1 else 0) q
/-- `C(q)=k P(Y>k)`. -/
noncomputable def C (n k : ℕ) (q : ℝ) : ℝ := k * binE n (fun j => if k < j then 1 else 0) q
/-- `L(q)=∫_q^1 D(z) dz`. -/
noncomputable def L (n k : ℕ) (q : ℝ) : ℝ := ∫ z in q..1, D n k z
/-- `I(q)=∫_q^1 D(z) dz/z`. -/
noncomputable def I (n k : ℕ) (q : ℝ) : ℝ := ∫ z in q..1, D n k z / z
/-- `J(q)=(1-q)D(q)-L(q)`. -/
noncomputable def J (n k : ℕ) (q : ℝ) : ℝ := (1 - q) * D n k q - L n k q
/-- `H_V(q)=I(q)/D(q)`. -/
noncomputable def HV (n k : ℕ) (q : ℝ) : ℝ := I n k q / D n k q
/-- `H_P(q)=(I(q)-L(q))/J(q)`. -/
noncomputable def HP (n k : ℕ) (q : ℝ) : ℝ := (I n k q - L n k q) / J n k q
/-- `h(q)=k P_k(q)/D(q)`, `P_k(q)=P(Z=k)`. -/
noncomputable def h (n k : ℕ) (q : ℝ) : ℝ := k * binP (n - 1) k q / D n k q
/-- `γ(q)=J(q)/((1-q)D(q))`. -/
noncomputable def gam (n k : ℕ) (q : ℝ) : ℝ := J n k q / ((1 - q) * D n k q)
/-- `-D'(q)`, the density of the `k`th smallest of `n-1` uniform draws. -/
noncomputable def dD (n k : ℕ) (q : ℝ) : ℝ := ((n - 1 : ℕ) : ℝ) * binP (n - 1 - 1) (k - 1) q
/-- `W(x)=A(x)+n x I(x)`. -/
noncomputable def W (n k : ℕ) (x : ℝ) : ℝ := A n k x + n * x * I n k x
/-- `Θ(q)=D(q)-λ I(q)`. -/
noncomputable def Theta (n k : ℕ) (lam q : ℝ) : ℝ := D n k q - lam * I n k q
/-- `Δ(q)=λ[I(q)-L(q)]-J(q)`. -/
noncomputable def Delta (n k : ℕ) (lam q : ℝ) : ℝ := lam * (I n k q - L n k q) - J n k q
/-- `B(q)=λA(q)-C(q)`. -/
noncomputable def B (n k : ℕ) (lam q : ℝ) : ℝ := lam * A n k q - C n k q

variable {n k : ℕ}

theorem A_eq_sum (q : ℝ) : A n k q = ∑ j ∈ range (n + 1), ((min j k : ℕ) : ℝ) * binP n j q := rfl

theorem D_eq_sum (hkn : k ≤ n) (hk : 1 ≤ k) (q : ℝ) :
    D n k q = ∑ j ∈ range k, binP (n - 1) j q := by
  unfold D binE
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j; simp; omega

theorem continuous_A : Continuous (A n k) := continuous_binE _ _
theorem continuous_D : Continuous (D n k) := continuous_binE _ _
theorem continuous_C : Continuous (C n k) := (continuous_binE _ _).const_mul _
theorem continuous_dD : Continuous (dD n k) := (continuous_binP _ _).const_mul _

theorem hasDerivAt_A (q : ℝ) : HasDerivAt (A n k) (n * D n k q) q := by
  refine (hasDerivAt_binE n _ q).congr_deriv ?_
  congr 1
  refine binE_congr (fun j _ => ?_) q
  split_ifs with hj
  · rw [min_eq_left (by omega), min_eq_left (by omega)]; push_cast; ring
  · rw [min_eq_right (by omega), min_eq_right (by omega)]; ring

theorem hasDerivAt_D (hk : 1 ≤ k) (q : ℝ) : HasDerivAt (D n k) (-dD n k q) q := by
  refine (hasDerivAt_binE (n - 1) _ q).congr_deriv ?_
  unfold dD
  rw [← mul_neg]
  congr 1
  unfold binE
  by_cases hm : k - 1 ≤ n - 1 - 1
  · rw [Finset.sum_eq_single (k - 1)]
    · beta_reduce; rw [if_neg (by omega), if_pos (by omega)]; ring
    · intro j _ hj
      have : (j + 1 < k) ↔ (j < k) := by omega
      simp [this]
    · intro hh; simp at hh; omega
  · rw [binP_eq_zero_of_lt (by omega), neg_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp at hj
    beta_reduce; rw [if_pos (by omega), if_pos (by omega)]; ring

/-- `q·(-D') = k P_k`. -/
theorem q_mul_dD (hk : 1 ≤ k) (hkn : k < n) (q : ℝ) :
    q * dD n k q = k * binP (n - 1) k q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold dD binP
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl]
  have h' : ((m : ℝ) + 1) * m.choose j = (m + 1).choose (j + 1) * ((j : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m j
  have e : m + 1 - (j + 1) = m - j := by omega
  rw [e]; push_cast
  linear_combination (q ^ (j + 1) * (1 - q) ^ (m - j)) * h'

theorem hasDerivAt_C (q : ℝ) : HasDerivAt (C n k) (n * (k * binP (n - 1) k q)) q := by
  refine ((hasDerivAt_binE n _ q).const_mul (k : ℝ)).congr_deriv ?_
  have : binE (n - 1) (fun j => (if k < j + 1 then (1 : ℝ) else 0) - if k < j then 1 else 0) q
      = binP (n - 1) k q := by
    unfold binE
    by_cases hm : k ≤ n - 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        have : (k < j + 1) ↔ (k < j) := by omega
        simp [this]
      · intro hh; simp at hh; omega
    · rw [binP_eq_zero_of_lt (by omega)]
      refine Finset.sum_eq_zero fun j hj => ?_
      simp at hj
      beta_reduce; rw [if_neg (by omega), if_neg (by omega)]; ring
  rw [this]; ring

/-- `A - C = n q D`. -/
theorem A_sub_C (q : ℝ) : A n k q - C n k q = n * q * D n k q := by
  unfold A C D
  rw [← binE_const_mul, ← binE_sub]
  have := binE_id_mul n (fun j => if j < k + 1 then 1 else 0) q
  simp only [Nat.add_lt_add_iff_right] at this
  rw [← this]
  refine binE_congr (fun j _ => ?_) q
  by_cases hj : k < j
  · rw [if_pos hj, if_neg (by omega), min_eq_right hj.le]; ring
  · rw [if_neg hj, if_pos (by omega), min_eq_left (by omega)]; ring

theorem D_zero (hk : 1 ≤ k) : D n k 0 = 1 := by
  unfold D; rw [binE_zero, if_pos (by omega)]

theorem D_one (hkn : k < n) : D n k 1 = 0 := by
  unfold D; rw [binE_one, if_neg (by omega)]

theorem A_zero : A n k 0 = 0 := by unfold A; rw [binE_zero]; simp

theorem A_one (hkn : k ≤ n) : A n k 1 = k := by unfold A; rw [binE_one, min_eq_right hkn]

theorem C_zero : C n k 0 = 0 := by unfold C; rw [binE_zero]; simp

theorem C_one (hkn : k < n) : C n k 1 = k := by unfold C; rw [binE_one, if_pos hkn, mul_one]

theorem D_pos (hk : 1 ≤ k) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < D n k q := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [D_zero hk]; exact one_pos
  · exact binE_pos (fun j _ => by split_ifs <;> simp) (Nat.zero_le _)
      (by rw [if_pos (by omega)]; exact one_pos) h0 h1

theorem D_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ D n k q :=
  binE_nonneg (fun j _ => by split_ifs <;> simp) h0 h1

theorem D_le_one {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : D n k q ≤ 1 := by
  have := binE_mono (m := n - 1) (f := fun j => if j < k then (1 : ℝ) else 0) (g := fun _ => 1)
    (fun j _ => by beta_reduce; split_ifs <;> simp) h0 h1
  rwa [binE_const] at this

theorem A_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ A n k q :=
  binE_nonneg (fun j _ => by positivity) h0 h1

theorem A_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : A n k q ≤ k := by
  have := binE_mono (m := n) (f := fun j => ((min j k : ℕ) : ℝ)) (g := fun _ => k)
    (fun j _ => by beta_reduce; exact_mod_cast min_le_right _ _) h0 h1
  rwa [binE_const] at this

theorem A_le_nq {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : A n k q ≤ n * q := by
  have h2 := binE_id_mul n (fun _ => 1) q
  simp only [mul_one, binE_const] at h2
  rw [← h2]
  exact binE_mono (fun j _ => by exact_mod_cast min_le_left _ _) h0 h1

theorem C_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ C n k q :=
  mul_nonneg (Nat.cast_nonneg _) (binE_nonneg (fun j _ => by split_ifs <;> simp) h0 h1)

theorem C_le_A {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : C n k q ≤ A n k q := by
  have := A_sub_C (n := n) (k := k) q
  have h3 := D_nonneg (n := n) (k := k) h0 h1
  have : 0 ≤ (n : ℝ) * q * D n k q := by positivity
  linarith

theorem dD_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ dD n k q :=
  mul_nonneg (Nat.cast_nonneg _) (binP_nonneg h0 h1)

theorem dD_pos (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < dD n k q :=
  mul_pos (by exact_mod_cast (by omega : 0 < n - 1)) (binP_pos (by omega) h0 h1)

theorem C_pos (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < C n k q :=
  mul_pos (by exact_mod_cast hk) (binE_pos (fun j _ => by split_ifs <;> simp) le_rfl
    (by rw [if_pos hkn]; exact one_pos) h0 h1)

theorem A_strictMonoOn (hk : 1 ≤ k) (hn : 1 ≤ n) : StrictMonoOn (A n k) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_A.continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  rw [(hasDerivAt_A q).deriv]
  exact mul_pos (by exact_mod_cast hn) (D_pos hk hq.1.le hq.2)

theorem A_pos (hk : 1 ≤ k) (hn : 1 ≤ n) {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) : 0 < A n k q := by
  have := A_strictMonoOn hk hn ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h1⟩ h0
  rwa [A_zero] at this

theorem A_lt (hk : 1 ≤ k) (hkn : k ≤ n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : A n k q < k := by
  have := A_strictMonoOn (n := n) hk (hk.trans hkn) ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1
  rwa [A_one hkn] at this

theorem D_strictAntiOn (hk : 1 ≤ k) (hkn : k < n) : StrictAntiOn (D n k) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_D.continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  rw [(hasDerivAt_D hk q).deriv]
  linarith [dD_pos hk hkn hq.1 hq.2]

/-! ### The two integrals -/

theorem hasDerivAt_L (q : ℝ) : HasDerivAt (L n k) (-D n k q) q :=
  intervalIntegral.integral_hasDerivAt_left (continuous_D.intervalIntegrable _ _)
    (continuous_D.stronglyMeasurableAtFilter _ _) continuous_D.continuousAt

theorem L_eq (hkn : k ≤ n) (hn : 1 ≤ n) (q : ℝ) : L n k q = (k - A n k q) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : ∫ z in q..1, (n : ℝ) * D n k z = A n k 1 - A n k q :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hasDerivAt_A z)
      ((continuous_D.const_mul _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, A_one hkn] at this
  unfold L; field_simp; linarith

theorem n_mul_L (hkn : k ≤ n) (hn : 1 ≤ n) (q : ℝ) : n * L n k q = k - A n k q := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [L_eq hkn hn]; field_simp

theorem continuous_L : Continuous (L n k) :=
  continuous_iff_continuousAt.2 fun q => (hasDerivAt_L q).continuousAt

theorem L_one : L n k 1 = 0 := by simp [L]
theorem I_one : I n k 1 = 0 := by simp [I]
theorem J_one : J n k 1 = 0 := by simp [J, L_one]

theorem Ddiv_continuousOn : ContinuousOn (fun z => D n k z / z) (Ioi 0) :=
  continuous_D.continuousOn.div continuousOn_id fun z hz => ne_of_gt hz

theorem Ddiv_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun z => D n k z / z) volume a b :=
  (Ddiv_continuousOn.mono fun z hz => (lt_min ha hb).trans_le hz.1).intervalIntegrable

theorem hasDerivAt_I {q : ℝ} (hq : 0 < q) : HasDerivAt (I n k) (-(D n k q / q)) q :=
  intervalIntegral.integral_hasDerivAt_left (Ddiv_intervalIntegrable hq one_pos)
    (Ddiv_continuousOn.stronglyMeasurableAtFilter isOpen_Ioi _ hq)
    (Ddiv_continuousOn.continuousAt (Ioi_mem_nhds hq))

theorem continuousOn_I : ContinuousOn (I n k) (Ioi 0) := fun _ hq =>
  (hasDerivAt_I hq).continuousAt.continuousWithinAt

theorem L_pos (hk : 1 ≤ k) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < L n k q := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_D.intervalIntegrable _ _)
    (fun z hz => D_pos hk (h0.trans hz.1.le) hz.2) h1

theorem L_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ L n k q :=
  intervalIntegral.integral_nonneg h1 fun _ hz => D_nonneg (h0.trans hz.1) hz.2

theorem I_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ I n k q :=
  intervalIntegral.integral_nonneg h1 fun _ hz =>
    div_nonneg (D_nonneg (h0.trans hz.1) hz.2) (h0.trans hz.1)

theorem I_pos (hk : 1 ≤ k) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < I n k q := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (Ddiv_intervalIntegrable h0 one_pos)
    (fun z hz => div_pos (D_pos hk (h0.trans hz.1).le hz.2) (h0.trans hz.1)) h1

theorem I_strictAntiOn (hk : 1 ≤ k) : StrictAntiOn (I n k) (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (continuousOn_I.mono fun x hx => hx.1) fun q hq => ?_
  rw [interior_Ioc] at hq
  rw [(hasDerivAt_I hq.1).deriv]
  linarith [div_pos (D_pos (n := n) hk hq.1.le hq.2) hq.1]

theorem L_strictAntiOn (hk : 1 ≤ k) : StrictAntiOn (L n k) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_L.continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  rw [(hasDerivAt_L q).deriv]
  linarith [D_pos (n := n) hk hq.1.le hq.2]

theorem hasDerivAt_J (hk : 1 ≤ k) (q : ℝ) : HasDerivAt (J n k) (-((1 - q) * dD n k q)) q := by
  refine ((((hasDerivAt_id q).const_sub 1).mul (hasDerivAt_D hk q)).sub
    (hasDerivAt_L q)).congr_deriv ?_
  simp only [id]; ring

theorem continuous_J (hk : 1 ≤ k) : Continuous (J n k) :=
  continuous_iff_continuousAt.2 fun q => (hasDerivAt_J hk q).continuousAt

theorem J_strictAntiOn (hk : 1 ≤ k) (hkn : k < n) : StrictAntiOn (J n k) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_J hk).continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  rw [(hasDerivAt_J hk q).deriv]
  linarith [mul_pos (sub_pos.2 hq.2) (dD_pos hk hkn hq.1 hq.2)]

theorem J_pos (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < J n k q := by
  have := J_strictAntiOn hk hkn ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1
  rwa [J_one] at this

theorem J_nonneg (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ J n k q := by
  rcases h1.eq_or_lt with rfl | h1
  · rw [J_one]
  · exact (J_pos hk hkn h0 h1).le

theorem J_zero (hk : 1 ≤ k) (hkn : k ≤ n) : J n k 0 = 1 - k / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [J, D_zero hk, L_eq hkn (by omega), A_zero]; ring

theorem hasDerivAt_W {x : ℝ} (hx : 0 < x) : HasDerivAt (W n k) (n * I n k x) x := by
  refine ((hasDerivAt_A x).add (((hasDerivAt_id x).const_mul (n : ℝ)).mul
    (hasDerivAt_I hx))).congr_deriv ?_
  simp only [id]; field_simp; ring

/-! ### The hazard `h` -/

theorem h_mul_D (hk : 1 ≤ k) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    h n k q * D n k q = k * binP (n - 1) k q := by
  unfold h; rw [div_mul_cancel₀]; exact (D_pos hk h0 h1).ne'

theorem dD_eq (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    dD n k q = h n k q * D n k q / q := by
  rw [h_mul_D hk h0.le h1, ← q_mul_dD hk hkn]; field_simp

theorem h_zero (hk : 1 ≤ k) : h n k 0 = 0 := by
  unfold h binP; simp [show k ≠ 0 by omega]

theorem h_pos (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < h n k q :=
  div_pos (mul_pos (by exact_mod_cast hk) (binP_pos (by omega) h0 h1)) (D_pos hk h0.le h1)

theorem h_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ h n k q :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (binP_nonneg h0 h1)) (D_nonneg h0 h1)

theorem h_strictMonoOn (hk : 1 ≤ k) (hkn : k < n) : StrictMonoOn (h n k) (Ico 0 1) := by
  intro q hq z hz hqz
  rcases hq.1.eq_or_lt with h0 | h0
  · rw [← h0, h_zero hk]; exact h_pos hk hkn (hq.1.trans_lt hqz) hz.2
  unfold h
  rw [div_lt_div_iff₀ (D_pos hk hq.1 hq.2) (D_pos hk hz.1 hz.2), mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (by exact_mod_cast hk)
  rw [D_eq_sum hkn.le hk, D_eq_sum hkn.le hk, mul_sum, mul_sum]
  refine sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩ fun j hj => ?_
  rw [mul_comm (binP (n-1) k z)]
  exact binP_mlr_strict h0 hqz hz.2 (by simpa using hj) (by omega)

theorem continuousOn_h (hk : 1 ≤ k) : ContinuousOn (h n k) (Ico 0 1) :=
  ((continuous_binP _ _).const_mul _).continuousOn.div continuous_D.continuousOn
    fun q hq => (D_pos hk hq.1 hq.2).ne'

/-- `D` is small relative to `kP_k` near one. -/
theorem exists_D_le (hk : 1 ≤ k) (hkn : k < n) :
    ∃ M : ℝ, 0 < M ∧ ∀ q, 1 / 2 ≤ q → q < 1 → D n k q ≤ M * (1 - q) * (k * binP (n - 1) k q) := by
  refine ⟨2 * ∑ j ∈ range k, ((n - 1).choose j : ℝ) , ?_, fun q hq h1 => ?_⟩
  · have : 0 < ∑ j ∈ range k, ((n - 1).choose j : ℝ) :=
      sum_pos (fun j hj => by
        simp at hj; exact_mod_cast Nat.choose_pos (by omega)) ⟨0, by simp; omega⟩
    linarith
  · rw [D_eq_sum hkn.le hk, mul_sum, sum_mul, sum_mul]
    refine sum_le_sum fun j hj => ?_
    simp at hj
    unfold binP
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hc : (1 : ℝ) ≤ (n - 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have e1 : n - 1 - j = (n - 1 - k) + (k - j - 1) + 1 := by omega
    have e2 : k = j + (k - j - 1) + 1 := by omega
    have h0 : 0 ≤ 1 - q := by linarith
    have hr : (1 - q) ^ (k - j - 1) ≤ q ^ (k - j - 1) := pow_le_pow_left₀ h0 (by linarith) _
    have e3 : q ^ k = q ^ j * q ^ (k - j - 1) * q := by rw [← pow_add, ← pow_succ]; congr 1
    rw [e1, pow_succ, pow_add, e3]
    have q0 : 0 < q := by linarith
    have s1 : (1 - q) ^ (k - j - 1) ≤ 2 * (k * ((n - 1).choose k : ℝ)) * (q ^ (k - j - 1) * q) := by
      have p1 : (1 : ℝ) ≤ k * ((n - 1).choose k : ℝ) := by nlinarith
      have p2 : 0 ≤ q ^ (k - j - 1) * q := by positivity
      have p3 : 0 ≤ q ^ (k - j - 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right p1 p2]
    have s2 : 0 ≤ ((n - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (n - 1 - k) * (1 - q) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left s1 s2]

/-- `h → ∞` at one, in quantitative form. -/
theorem exists_inv_h_le (hk : 1 ≤ k) (hkn : k < n) :
    ∃ M : ℝ, 0 < M ∧ ∀ q, 1 / 2 ≤ q → q < 1 → 1 / h n k q ≤ M * (1 - q) := by
  obtain ⟨M, hM, H⟩ := exists_D_le hk hkn
  refine ⟨M, hM, fun q hq h1 => ?_⟩
  have h0 : 0 < q := by linarith
  have : 0 < (k : ℝ) * binP (n - 1) k q :=
    mul_pos (by exact_mod_cast hk) (binP_pos (by omega) h0 h1)
  unfold h
  rw [one_div_div, div_le_iff₀ this]
  exact H q hq h1

theorem tendsto_inv_h (hk : 1 ≤ k) (hkn : k < n) :
    Tendsto (fun q => 1 / h n k q) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨M, hM, H⟩ := exists_inv_h_le hk hkn
  have h1 : Tendsto (fun q : ℝ => M * (1 - q)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun q : ℝ => M * (1 - q)) (𝓝 1) (𝓝 (M * (1 - 1))) :=
      (Continuous.tendsto (by fun_prop) _)
    simp only [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hm : ∀ᶠ q : ℝ in 𝓝[<] 1, 1 / 2 ≤ q ∧ q < 1 := by
    filter_upwards [Ico_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with q hq using hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hm] with q hq
    exact (one_div_pos.2 (h_pos hk hkn (by linarith [hq.1]) hq.2)).le
  · filter_upwards [hm] with q hq using H q hq.1 hq.2

theorem tendsto_h_atTop (hk : 1 ≤ k) (hkn : k < n) : Tendsto (h n k) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun q => 1 / h n k q) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_h hk hkn, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
    exact one_div_pos.2 (h_pos hk hkn hq.1 hq.2)
  refine (tendsto_inv_nhdsGT_zero.comp h1).congr fun q => by simp

/-! ### The averages -/

theorem integral_dD (hk : 1 ≤ k) (hkn : k < n) (q : ℝ) : ∫ z in q..1, dD n k z = D n k q := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q) (b := 1)
    (f := fun z => -D n k z) (f' := dD n k)
    (fun z _ => by simpa using (hasDerivAt_D (n := n) hk z).neg) (continuous_dD.intervalIntegrable _ _)
  rw [this]; simp only [D_one hkn]; ring

theorem integral_one_sub_dD (hk : 1 ≤ k) (q : ℝ) :
    ∫ z in q..1, (1 - z) * dD n k z = J n k q := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := q) (b := 1)
    (f := fun z => -J n k z) (f' := fun z => (1 - z) * dD n k z)
    (fun z _ => by simpa using (hasDerivAt_J (n := n) hk z).neg)
    (((continuous_const.sub continuous_id).mul continuous_dD).intervalIntegrable _ _)
  rw [this]; simp only [J_one]; ring

theorem I_sub_L {q : ℝ} (hq : 0 < q) :
    I n k q - L n k q = ∫ z in q..1, (1 - z) * (D n k z / z) := by
  unfold I L
  rw [← intervalIntegral.integral_sub (Ddiv_intervalIntegrable hq one_pos)
    (continuous_D.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun z hz => ?_
  have : 0 < z := (lt_min hq one_pos).trans_le hz.1
  field_simp

theorem h_mul_I_lt (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    h n k q * I n k q < D n k q := by
  rw [← integral_dD hk hkn q, I, ← intervalIntegral.integral_const_mul]
  have key : ∀ z ∈ Ioo q 1, h n k q * (D n k z / z) < dD n k z := by
    intro z hz
    rw [dD_eq hk hkn (h0.trans hz.1) hz.2, mul_div_assoc]
    exact mul_lt_mul_of_pos_right (h_strictMonoOn hk hkn ⟨h0.le, h1⟩ ⟨(h0.trans hz.1).le, hz.2⟩ hz.1)
      (div_pos (D_pos hk (h0.trans hz.1).le hz.2) (h0.trans hz.1))
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h1 ?_
    continuous_dD.continuousOn ?_ ⟨(q + 1) / 2, ⟨by linarith, by linarith⟩, key _ ⟨by linarith, by linarith⟩⟩
  · exact continuousOn_const.mul (Ddiv_continuousOn.mono fun z hz => h0.trans_le hz.1)
  · intro z hz
    rcases hz.2.eq_or_lt with rfl | h2
    · rw [D_one hkn]; simpa using dD_nonneg zero_le_one le_rfl
    · exact (key z ⟨hz.1, h2⟩).le

theorem h_mul_I_sub_L_lt (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    h n k q * (I n k q - L n k q) < J n k q := by
  rw [← integral_one_sub_dD hk q, I_sub_L h0, ← intervalIntegral.integral_const_mul]
  have key : ∀ z ∈ Ioo q 1, h n k q * ((1 - z) * (D n k z / z)) < (1 - z) * dD n k z := by
    intro z hz
    rw [dD_eq hk hkn (h0.trans hz.1) hz.2, mul_div_assoc, mul_left_comm]
    refine mul_lt_mul_of_pos_left ?_ (sub_pos.2 hz.2)
    exact mul_lt_mul_of_pos_right (h_strictMonoOn hk hkn ⟨h0.le, h1⟩ ⟨(h0.trans hz.1).le, hz.2⟩ hz.1)
      (div_pos (D_pos hk (h0.trans hz.1).le hz.2) (h0.trans hz.1))
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h1 ?_
    ((continuous_const.sub continuous_id).mul continuous_dD).continuousOn ?_
    ⟨(q + 1) / 2, ⟨by linarith, by linarith⟩, key _ ⟨by linarith, by linarith⟩⟩
  · exact continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.mul
      (Ddiv_continuousOn.mono fun z hz => h0.trans_le hz.1))
  · intro z hz
    rcases hz.2.eq_or_lt with rfl | h2
    · simp
    · exact (key z ⟨hz.1, h2⟩).le

theorem HV_mul_D (hk : 1 ≤ k) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HV n k q * D n k q = I n k q := div_mul_cancel₀ _ (D_pos hk h0 h1).ne'

theorem HP_mul_J (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HP n k q * J n k q = I n k q - L n k q := div_mul_cancel₀ _ (J_pos hk hkn h0 h1).ne'

theorem HV_pos (hk : 1 ≤ k) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < HV n k q :=
  div_pos (I_pos hk h0 h1) (D_pos hk h0.le h1)

theorem HV_lt_inv_h (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HV n k q < 1 / h n k q := by
  rw [HV, div_lt_div_iff₀ (D_pos hk h0.le h1) (h_pos hk hkn h0 h1), one_mul, mul_comm]
  exact h_mul_I_lt hk hkn h0 h1

theorem HP_lt_inv_h (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HP n k q < 1 / h n k q := by
  rw [HP, div_lt_div_iff₀ (J_pos hk hkn h0.le h1) (h_pos hk hkn h0 h1), one_mul, mul_comm]
  exact h_mul_I_sub_L_lt hk hkn h0 h1

/-- First equation in (B-4). -/
theorem hasDerivAt_HV (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (HV n k) ((h n k q * HV n k q - 1) / q) q := by
  have hD := D_pos (n := n) hk h0.le h1
  refine ((hasDerivAt_I h0).div (hasDerivAt_D hk q) hD.ne').congr_deriv ?_
  rw [dD_eq hk hkn h0 h1, HV]
  field_simp; ring

theorem gam_pos (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < gam n k q :=
  div_pos (J_pos hk hkn h0 h1) (mul_pos (sub_pos.2 h1) (D_pos hk h0 h1))

/-- Second equation in (B-4). -/
theorem hasDerivAt_HP (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (HP n k) ((h n k q * HP n k q - 1) / (q * gam n k q)) q := by
  have hD := D_pos (n := n) hk h0.le h1
  have hJ := J_pos hk hkn h0.le h1
  have h1q : 1 - q ≠ 0 := (sub_pos.2 h1).ne'
  refine (((hasDerivAt_I h0).sub (hasDerivAt_L q)).div (hasDerivAt_J hk q) hJ.ne').congr_deriv ?_
  rw [dD_eq hk hkn h0 h1, HP, gam]
  simp only [Pi.sub_apply]
  field_simp; ring

theorem HV_strictAntiOn (hk : 1 ≤ k) (hkn : k < n) : StrictAntiOn (HV n k) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun q hq => (hasDerivAt_HV hk hkn hq.1 hq.2).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioo] at hq
  rw [(hasDerivAt_HV hk hkn hq.1 hq.2).deriv]
  refine div_neg_of_neg_of_pos ?_ hq.1
  have := HV_lt_inv_h hk hkn hq.1 hq.2
  rw [lt_div_iff₀ (h_pos hk hkn hq.1 hq.2)] at this
  linarith

theorem HP_strictAntiOn (hk : 1 ≤ k) (hkn : k < n) : StrictAntiOn (HP n k) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun q hq => (hasDerivAt_HP hk hkn hq.1 hq.2).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioo] at hq
  rw [(hasDerivAt_HP hk hkn hq.1 hq.2).deriv]
  refine div_neg_of_neg_of_pos ?_ (mul_pos hq.1 (gam_pos hk hkn hq.1.le hq.2))
  have := HP_lt_inv_h hk hkn hq.1 hq.2
  rw [lt_div_iff₀ (h_pos hk hkn hq.1 hq.2)] at this
  linarith

/-- `Γ(q)=J(q)(H_P(q)-H_V(q))`. -/
noncomputable def Gam (n k : ℕ) (q : ℝ) : ℝ := J n k q * (HP n k q - HV n k q)

theorem Gam_eq (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Gam n k q = I n k q - L n k q - J n k q * HV n k q := by
  unfold Gam; rw [mul_sub, mul_comm, HP_mul_J hk hkn h0 h1]

theorem hasDerivAt_Gam (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (Gam n k) (L n k q * ((h n k q * HV n k q - 1) / q)) q := by
  have e : Gam n k =ᶠ[𝓝 q] fun q => I n k q - L n k q - J n k q * HV n k q := by
    filter_upwards [Ioo_mem_nhds h0 h1] with z hz using Gam_eq hk hkn hz.1.le hz.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  refine (((hasDerivAt_I h0).sub (hasDerivAt_L q)).sub
    ((hasDerivAt_J hk q).mul (hasDerivAt_HV hk hkn h0 h1))).congr_deriv ?_
  have hD := D_pos (n := n) hk h0.le h1
  rw [dD_eq hk hkn h0 h1, J]
  field_simp; ring

theorem tendsto_HP_one (hk : 1 ≤ k) (hkn : k < n) : Tendsto (HP n k) (𝓝[<] 1) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_h hk hkn) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
    refine div_nonneg ?_ (J_pos hk hkn hq.1.le hq.2).le
    rw [I_sub_L hq.1]
    refine intervalIntegral.integral_nonneg hq.2.le fun z hz => ?_
    have : 0 < z := hq.1.trans_le hz.1
    exact mul_nonneg (by linarith [hz.2]) (div_nonneg (D_nonneg this.le hz.2) this.le)
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
    exact (HP_lt_inv_h hk hkn hq.1 hq.2).le

theorem tendsto_HV_one (hk : 1 ≤ k) (hkn : k < n) : Tendsto (HV n k) (𝓝[<] 1) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_h hk hkn) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
    exact (HV_pos hk hq.1 hq.2).le
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
    exact (HV_lt_inv_h hk hkn hq.1 hq.2).le

theorem tendsto_Gam_one (hk : 1 ≤ k) (hkn : k < n) : Tendsto (Gam n k) (𝓝[<] 1) (𝓝 0) := by
  have := ((continuous_J (n := n) hk).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  simpa using this.mul ((tendsto_HP_one hk hkn).sub (tendsto_HV_one hk hkn))

theorem Gam_strictAntiOn (hk : 1 ≤ k) (hkn : k < n) : StrictAntiOn (Gam n k) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun q hq => (hasDerivAt_Gam hk hkn hq.1 hq.2).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioo] at hq
  rw [(hasDerivAt_Gam hk hkn hq.1 hq.2).deriv]
  refine mul_neg_of_pos_of_neg (L_pos hk hq.1.le hq.2) (div_neg_of_neg_of_pos ?_ hq.1)
  have := HV_lt_inv_h hk hkn hq.1 hq.2
  rw [lt_div_iff₀ (h_pos hk hkn hq.1 hq.2)] at this
  linarith

theorem Gam_pos (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < Gam n k q := by
  set z := (q + 1) / 2
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨by simp only [z]; linarith, by simp only [z]; linarith⟩
  have h2 := Gam_strictAntiOn hk hkn ⟨h0, h1⟩ hz (by simp only [z]; linarith)
  refine lt_of_le_of_lt ?_ h2
  refine le_of_tendsto (tendsto_Gam_one hk hkn) ?_
  filter_upwards [Ioo_mem_nhdsLT hz.2] with y hy
  exact (Gam_strictAntiOn hk hkn hz ⟨hz.1.trans hy.1, hy.2⟩ hy.1).le

theorem HV_lt_HP (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HV n k q < HP n k q := by
  have := Gam_pos hk hkn h0 h1
  unfold Gam at this
  linarith [(pos_iff_pos_of_mul_pos this).1 (J_pos hk hkn h0.le h1)]

theorem tendsto_I_zero (hk : 1 ≤ k) : Tendsto (I n k) (𝓝[>] 0) atTop := by
  have hD : 0 < D n k (1/2) := D_pos hk (by norm_num) (by norm_num)
  have h1 : Tendsto (fun q : ℝ => D n k (1/2) * (Real.log (1/2) - Real.log q)) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop hD ?_
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left _ (Real.log (1/2))
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with q hq
  have e : I n k q = (∫ z in q..(1/2), D n k z / z) + I n k (1/2) :=
    (intervalIntegral.integral_add_adjacent_intervals (Ddiv_intervalIntegrable hq.1 (by norm_num))
      (Ddiv_intervalIntegrable (by norm_num) one_pos)).symm
  have h2 : ∫ z in q..(1/2), D n k (1/2) * z⁻¹ ≤ ∫ z in q..(1/2), D n k z / z := by
    refine intervalIntegral.integral_mono_on hq.2.le ?_ (Ddiv_intervalIntegrable hq.1 (by norm_num)) ?_
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (continuousOn_inv₀.mono fun z hz => ?_)
      exact ((lt_min hq.1 (by norm_num : (0 : ℝ) < 1/2)).trans_le hz.1).ne'
    · intro z hz
      have hz0 : 0 < z := hq.1.trans_le hz.1
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hz0.le)
      by_cases hkn : k < n
      · exact (D_strictAntiOn hk hkn).antitoneOn ⟨hz0.le, by linarith [hz.2]⟩
          ⟨by norm_num, by norm_num⟩ hz.2
      · have : ∀ x, D n k x = 1 := fun x => by
          unfold D
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · rw [binE_congr (g := fun _ => 1) (fun j hj => by rw [if_pos (by omega)])]
            exact binE_const _ _ _
          · rw [binE_congr (g := fun _ => 1) (fun j hj => by rw [if_pos (by omega)])]
            exact binE_const _ _ _
        rw [this, this]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hq.1 (by norm_num),
    Real.log_div (by norm_num) hq.1.ne'] at h2
  linarith [I_nonneg (n := n) (k := k) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)]

theorem tendsto_HV_zero (hk : 1 ≤ k) : Tendsto (HV n k) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_I_zero (n := n) hk)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
  rw [HV, le_div_iff₀ (D_pos hk hq.1.le hq.2)]
  exact mul_le_of_le_one_right (I_nonneg hq.1.le hq.2.le) (D_le_one hq.1.le hq.2.le)

theorem tendsto_HP_zero (hk : 1 ≤ k) (hkn : k < n) : Tendsto (HP n k) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_HV_zero (n := n) hk)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
  exact (HV_lt_HP hk hkn hq.1 hq.2).le

theorem continuousOn_HV (hk : 1 ≤ k) (hkn : k < n) : ContinuousOn (HV n k) (Ioo 0 1) :=
  fun q hq => (hasDerivAt_HV hk hkn hq.1 hq.2).continuousAt.continuousWithinAt

theorem continuousOn_HP (hk : 1 ≤ k) (hkn : k < n) : ContinuousOn (HP n k) (Ioo 0 1) :=
  fun q hq => (hasDerivAt_HP hk hkn hq.1 hq.2).continuousAt.continuousWithinAt

/-- A continuous strictly decreasing function on `(0,1)` from `∞` to `0` takes each positive value
exactly once. -/
theorem existsUnique_of_antitone {f : ℝ → ℝ} (hc : ContinuousOn f (Ioo 0 1))
    (ha : StrictAntiOn f (Ioo 0 1)) (h0 : Tendsto f (𝓝[>] 0) atTop)
    (h1 : Tendsto f (𝓝[<] 1) (𝓝 0)) {c : ℝ} (hcpos : 0 < c) :
    ∃! q, q ∈ Ioo (0 : ℝ) 1 ∧ f q = c := by
  obtain ⟨a, ha1, ha2⟩ := ((h0.eventually_gt_atTop c).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨b, hb1, hb2⟩ := ((h1.eventually_lt_const hcpos).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have hsub : uIcc a b ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset ha2 hb2
  obtain ⟨q, hq, hqc⟩ := intermediate_value_uIcc (hc.mono hsub)
    (Icc_subset_uIcc' ⟨hb1.le, ha1.le⟩ : c ∈ uIcc (f a) (f b))
  exact ⟨q, ⟨hsub hq, hqc⟩, fun z hz => ha.injOn hz.1 (hsub hq) (hz.2.trans hqc.symm)⟩

end RMUA
