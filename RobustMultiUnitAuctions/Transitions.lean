import RobustMultiUnitAuctions.StdGap
import RobustMultiUnitAuctions.FixedReserve

/-!
# The unique transition of the unrestricted ratio auction (Appendix E.2)
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {q z : ℝ}

theorem hasDerivAt_binP (m j : ℕ) (q : ℝ) : ∃ c, HasDerivAt (binP m j) c q := by
  have h1 : Differentiable ℝ (binP m j) := by unfold binP; fun_prop
  exact ⟨_, (h1 q).hasDerivAt⟩

/-- `h(q)` divided by the odds of `q` is `(n-k)P_{k-1}(q)/D(q)`. -/
theorem h_div_odds (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) :
    h n k q * (1 - q) / q = ((n : ℝ) - k) * (binP (n - 1) (k - 1) q / D n k q) := by
  have h2 := binP_step (n - 1) (k - 1) q
  have e1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [hk]; ring
  have e2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [(by omega : 1 ≤ n)]; ring
  rw [show k - 1 + 1 = k by omega, e1, e2] at h2
  have hD := (D_pos (n := n) hk h0.le h1).ne'
  unfold h
  field_simp
  linear_combination h2

theorem h_div_odds_mono (hk : 1 ≤ k) (hkn : k < n) :
    MonotoneOn (fun q => h n k q * (1 - q) / q) (Set.Ioo 0 1) := by
  intro q hq z hz hqz
  beta_reduce
  rw [h_div_odds hk hkn hq.1 hq.2, h_div_odds hk hkn hz.1 hz.2]
  have hn : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast hkn)
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  have p1 := binP_pos (by omega : k - 1 ≤ n - 1) hq.1 hq.2
  have p2 := binP_pos (by omega : k - 1 ≤ n - 1) hz.1 hz.2
  have d1 := D_pos (n := n) hk hq.1.le hq.2
  have d2 := D_pos (n := n) hk hz.1.le hz.2
  have := D_div_antitone hk hkn hq hz hqz
  beta_reduce at this
  rw [div_le_div_iff₀ p2 p1] at this
  rw [div_le_div_iff₀ d1 d2]; linarith

/-- `U/y` with `U=Ah-C` and `y=q/(1-q)`. -/
noncomputable def Uy (n k : ℕ) (q : ℝ) : ℝ := A n k q * (h n k q * (1 - q) / q) - C n k q * ((1 - q) / q)

theorem Uy_strictMono (hk : 1 ≤ k) (hkn : k < n) : StrictMonoOn (Uy n k) (Set.Ioo 0 1) := by
  have hder : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ g', 0 ≤ g' ∧
      HasDerivAt (Uy n k) (A n k q * g' + C n k q / q ^ 2) q := by
    intro q hq
    have hD := (D_pos (n := n) hk hq.1.le hq.2).ne'
    have hq0 := hq.1.ne'
    obtain ⟨c, hc⟩ := hasDerivAt_binP (n - 1) k q
    have h1 : HasDerivAt (fun q => h n k q * (1 - q) / q) _ q :=
      (((hc.const_mul (k : ℝ)).div (hasDerivAt_D hk q) hD).mul ((hasDerivAt_id q).const_sub 1)).div
        (hasDerivAt_id q) hq0
    set g' := deriv (fun q => h n k q * (1 - q) / q) q
    have h1' : HasDerivAt (fun q => h n k q * (1 - q) / q) g' q := h1.differentiableAt.hasDerivAt
    have hg : 0 ≤ g' := by
      have := (h_div_odds_mono hk hkn).derivWithin_nonneg (x := q)
      rwa [derivWithin_of_isOpen isOpen_Ioo hq] at this
    refine ⟨g', hg, ?_⟩
    have h2 : HasDerivAt (fun q : ℝ => (1 - q) / q) (-(1 / q ^ 2)) q := by
      refine (((hasDerivAt_id q).const_sub 1).div (hasDerivAt_id q) hq0).congr_deriv ?_
      simp only [id]; field_simp; ring
    refine (((hasDerivAt_A q).mul h1').sub ((hasDerivAt_C q).mul h2)).congr_deriv ?_
    rw [← h_mul_D hk hq.1.le hq.2]
    field_simp; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (fun q hq => ?_) fun q hq => ?_
  · obtain ⟨g', -, h1⟩ := hder q hq; exact h1.continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hq
    obtain ⟨g', hg, h1⟩ := hder q hq
    rw [h1.deriv]
    have h2 := C_pos hk hkn hq.1 hq.2
    have h3 := A_pos hk (by omega : 1 ≤ n) hq.1 hq.2.le
    have h4 := hq.1
    positivity

theorem Uy_pos (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) : 0 < Uy n k q := by
  have hh := h_pos hk hkn h0 h1
  have hs := pZero_spec hk hkn hh
  have e : pZero n k (h n k q) = q := (h_strictMonoOn hk hkn).injOn ⟨hs.1.1.le, hs.1.2⟩ ⟨h0.le, h1⟩ hs.2
  have := B_lt hk hkn hh (q := 0) ⟨le_rfl, zero_le_one⟩ (by rw [e]; exact h0.ne)
  rw [e, B_zero] at this
  have e2 : Uy n k q = B n k (h n k q) q * ((1 - q) / q) := by unfold Uy B; ring
  rw [e2]; exact mul_pos this (div_pos (sub_pos.2 h1) h0)

/-- `ω=q(k-A)/A`. -/
noncomputable def omg (n k : ℕ) (q : ℝ) : ℝ := q * (k - A n k q) / A n k q

theorem L_le (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 ≤ q) (h1 : q < 1) : n * L n k q ≤ k * ((1 - q) * D n k q) := by
  have hD := D_pos (n := n) hk h0 h1
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 := gam_monotoneOn hk hkn.le ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0
  rw [gam_zero hk hkn.le, gam, div_le_div_iff₀ hn (mul_pos (sub_pos.2 h1) hD)] at h2
  unfold J at h2; nlinarith

theorem omg_strictAnti (hk : 1 ≤ k) (hkn : k < n) : StrictAntiOn (omg n k) (Set.Ioc 0 1) := by
  have hn1 : 1 ≤ n := by omega
  have hder : ∀ q ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt (omg n k)
      ((A n k q * (k - A n k q) - k * (n * q * D n k q)) / A n k q ^ 2) q := by
    intro q hq
    have hA := (A_pos hk hn1 hq.1 hq.2).ne'
    refine (((hasDerivAt_id q).mul ((hasDerivAt_A q).const_sub (k : ℝ))).div (hasDerivAt_A q) hA).congr_deriv ?_
    simp only [id, Pi.mul_apply]; congr 1; ring
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (fun q hq => (hder q hq).continuousAt.continuousWithinAt)
    fun q hq => ?_
  rw [interior_Ioc] at hq
  rw [(hder q ⟨hq.1, hq.2.le⟩).deriv]
  have hA := A_pos hk hn1 hq.1 hq.2.le
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h1 := A_le_nq (n := n) (k := k) hq.1.le hq.2.le
  have h2 := L_le hk hkn hq.1.le hq.2
  rw [n_mul_L hkn.le hn1] at h2
  have hD := D_pos (n := n) hk hq.1.le hq.2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h3 : A n k q * (k - A n k q) ≤ (n * q) * (k * ((1 - q) * D n k q)) :=
    mul_le_mul h1 h2 (sub_nonneg.2 (A_le hq.1.le hq.2.le)) (mul_nonneg hn0.le hq.1.le)
  have h4 : 0 < n * q * k * D n k q * q := mul_pos (mul_pos (mul_pos (mul_pos hn0 hq.1) hk0) hD) hq.1
  nlinarith

/-- `T=C+ky`. -/
noncomputable def Tf (n k : ℕ) (q : ℝ) : ℝ := C n k q + k * (q / (1 - q))
/-- `S=I-DA/T`. -/
noncomputable def Sf (n k : ℕ) (q : ℝ) : ℝ := I n k q - D n k q * A n k q / Tf n k q
/-- The sign of `S'`: `U/y-kω/(1+ω)`. -/
noncomputable def Rf (n k : ℕ) (q : ℝ) : ℝ := Uy n k q - k + k / (1 + omg n k q)

section S
variable (hk : 1 ≤ k) (hkn : k < n)
include hk hkn

theorem Tf_ge (h0 : 0 < q) (h1 : q < 1) : k * q ≤ Tf n k q := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 := C_nonneg (n := n) (k := k) h0.le h1.le
  have h3 : q ≤ q / (1 - q) := by rw [le_div_iff₀ (sub_pos.2 h1)]; nlinarith
  unfold Tf; nlinarith

theorem Tf_pos (h0 : 0 < q) (h1 : q < 1) : 0 < Tf n k q :=
  (mul_pos (by exact_mod_cast hk) h0).trans_le (Tf_ge hk hkn h0 h1)

/-- The crossing identity in Appendix E.2. -/
theorem cross_eq (h0 : 0 < q) (h1 : q < 1) :
    A n k q * (I n k q - L n k q) - W n k q * J n k q = (1 - q) * Tf n k q * Sf n k q := by
  have hT := (Tf_pos hk hkn h0 h1).ne'
  have h2 := A_sub_C (n := n) (k := k) q
  have h3 := n_mul_L (k := k) hkn.le (by omega) q (n := n)
  have hq : 1 - q ≠ 0 := (sub_pos.2 h1).ne'
  have e : Tf n k q * Sf n k q = Tf n k q * I n k q - D n k q * A n k q := by
    unfold Sf; field_simp
  rw [mul_assoc, e]
  have e2 : (1 - q) * (Tf n k q * I n k q) = ((1 - q) * C n k q + k * q) * I n k q := by
    unfold Tf; field_simp
  rw [mul_sub (1 - q), e2]
  unfold W J
  linear_combination (I n k q * (1 - q)) * h2 + (q * I n k q) * h3

theorem hasDerivAt_Sf (h0 : 0 < q) (h1 : q < 1) : HasDerivAt (Sf n k)
    (D n k q / (q * Tf n k q ^ 2) * ((A n k q + k * (q / (1 - q))) * (q / (1 - q))) * Rf n k q) q := by
  have hT := (Tf_pos hk hkn h0 h1).ne'
  have hq : 1 - q ≠ 0 := (sub_pos.2 h1).ne'
  have hA := A_pos hk (by omega : 1 ≤ n) h0 h1.le
  have hkA := sub_pos.2 (A_lt (n := n) hk hkn.le h0.le h1)
  have dy : HasDerivAt (fun q : ℝ => q / (1 - q)) (1 / (1 - q) ^ 2) q := by
    refine ((hasDerivAt_id q).div ((hasDerivAt_id q).const_sub 1) hq).congr_deriv ?_
    simp only [id]; field_simp; ring
  have dT : HasDerivAt (Tf n k) (n * (h n k q * D n k q) + k * (1 / (1 - q) ^ 2)) q := by
    refine ((hasDerivAt_C q).add (dy.const_mul (k : ℝ))).congr_deriv ?_
    rw [h_mul_D hk h0.le h1]
  have dD' := hasDerivAt_D (n := n) hk q
  rw [dD_eq hk hkn h0 h1] at dD'
  refine ((hasDerivAt_I h0).sub ((dD'.mul (hasDerivAt_A q)).div dT hT)).congr_deriv ?_
  have h2 := A_sub_C (n := n) (k := k) q
  have eω : k / (1 + omg n k q) = k * A n k q / ((1 - q) * (A n k q + k * (q / (1 - q)))) := by
    have h3 : (1 - q) * (A n k q + k * (q / (1 - q))) = A n k q + q * (k - A n k q) := by field_simp; ring
    rw [h3]
    have h4 : A n k q + q * (k - A n k q) ≠ 0 := by have := mul_pos h0 hkA; positivity
    unfold omg; field_simp
  have h5 : A n k q + k * (q / (1 - q)) ≠ 0 := by
    have : 0 < q / (1 - q) := div_pos h0 (sub_pos.2 h1); positivity
  have key : D n k q / (q * Tf n k q ^ 2) * ((A n k q + k * (q / (1 - q))) * (q / (1 - q))) * Rf n k q =
      D n k q / (q * Tf n k q ^ 2) * ((A n k q + k * (q / (1 - q))) * (A n k q * h n k q - Tf n k q) +
        A n k q * k * (q / (1 - q)) / (1 - q)) := by
    rw [mul_assoc]
    congr 1
    unfold Rf
    rw [eω]
    have hq0 := h0.ne'
    have hU : q / (1 - q) * Uy n k q = A n k q * h n k q - C n k q := by unfold Uy; field_simp
    have eTT : Tf n k q = C n k q + k * (q / (1 - q)) := rfl
    generalize A n k q + k * (q / (1 - q)) = X at h5 ⊢
    have e1 : X * (q / (1 - q)) * (k * A n k q / ((1 - q) * X)) = A n k q * k * (q / (1 - q)) / (1 - q) := by
      field_simp
    rw [mul_add, e1, eTT]
    linear_combination X * hU
  rw [key]
  have hq0 := h0.ne'
  simp only [Pi.mul_apply]
  have e3 : C n k q = A n k q - n * q * D n k q := by linarith
  have eT : Tf n k q = A n k q - n * q * D n k q + k * (q / (1 - q)) := by unfold Tf; rw [e3]
  have : -(D n k q / q) - ((-(h n k q * D n k q / q) * A n k q + D n k q * (n * D n k q)) * Tf n k q -
      D n k q * A n k q * (n * (h n k q * D n k q) + k * (1 / (1 - q) ^ 2))) / Tf n k q ^ 2 =
      D n k q / (q * Tf n k q ^ 2) * (- Tf n k q ^ 2 + (h n k q * A n k q - n * q * D n k q) * Tf n k q +
        A n k q * (n * q * (h n k q * D n k q) + k * q * (1 / (1 - q) ^ 2))) := by
    field_simp; ring
  rw [this]
  congr 1
  have e4 : k * (q / (1 - q)) = Tf n k q - A n k q + n * q * D n k q := by rw [eT]; ring
  have e5 : A n k q * k * (q / (1 - q)) / (1 - q) = A n k q * (k * q * (1 / (1 - q) ^ 2)) := by
    field_simp
  rw [e5, e4]; ring

theorem Rf_strictMono : StrictMonoOn (Rf n k) (Set.Ioo 0 1) := by
  intro q hq z hz hqz
  have h1 := Uy_strictMono hk hkn hq hz hqz
  have h2 := omg_strictAnti hk hkn ⟨hq.1, hq.2.le⟩ ⟨hz.1, hz.2.le⟩ hqz
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : 0 ≤ omg n k z := div_nonneg (mul_nonneg hz.1.le (sub_nonneg.2 (A_le hz.1.le hz.2.le)))
    (A_pos hk (by omega : 1 ≤ n) hz.1 hz.2.le).le
  have h4 : k / (1 + omg n k q) ≤ k / (1 + omg n k z) :=
    div_le_div_of_nonneg_left hk0.le (by linarith) (by linarith)
  unfold Rf; linarith

theorem Sf_deriv_sign (h0 : 0 < q) (h1 : q < 1) : ∃ c > 0, HasDerivAt (Sf n k) (c * Rf n k q) q := by
  refine ⟨_, ?_, hasDerivAt_Sf hk hkn h0 h1⟩
  have hD := D_pos (n := n) hk h0.le h1
  have hT := Tf_pos hk hkn h0 h1
  have hA := A_pos hk (by omega : 1 ≤ n) h0 h1.le
  have hy : 0 < q / (1 - q) := div_pos h0 (sub_pos.2 h1)
  positivity

theorem DAT_mem (h0 : 0 < q) (h1 : q < 1) :
    0 ≤ D n k q * A n k q / Tf n k q ∧ D n k q * A n k q / Tf n k q ≤ D n k q * (n / k) := by
  have hD := D_pos (n := n) hk h0.le h1
  have hT := Tf_pos hk hkn h0 h1
  have hA := A_pos hk (by omega : 1 ≤ n) h0 h1.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD.le
  rw [div_le_div_iff₀ hT hk0]
  have h2 := Tf_ge hk hkn h0 h1
  have h3 := A_le_nq (n := n) (k := k) h0.le h1.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left h2 hn0]

theorem tendsto_Sf_one : Tendsto (Sf n k) (𝓝[<] 1) (𝓝 0) := by
  have hI : Tendsto (I n k) (𝓝[<] 1) (𝓝 0) := by
    have := (hasDerivAt_I (n := n) (k := k) one_pos).continuousAt.tendsto
    rw [I_one] at this; exact this.mono_left nhdsWithin_le_nhds
  have hD : Tendsto (fun q => D n k q * ((n : ℝ) / k)) (𝓝[<] 1) (𝓝 0) := by
    have := ((continuous_D (n := n) (k := k)).mul_const ((n : ℝ) / k)).tendsto 1
    rw [D_one hkn, zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun q => D n k q * A n k q / Tf n k q) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD ?_ ?_ <;>
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
    · exact (DAT_mem hk hkn hq.1 hq.2).1
    · exact (DAT_mem hk hkn hq.1 hq.2).2
  simpa using hI.sub h2

theorem exists_Rf_nonneg : ∃ q ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Rf n k q := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn1 : 1 ≤ n := by omega
  have hu := Uy_pos hk hkn (q := 1 / 2) (by norm_num) (by norm_num)
  have hc : ContinuousAt (omg n k) 1 := by
    refine (continuousAt_id.mul (continuousAt_const.sub continuous_A.continuousAt)).div
      continuous_A.continuousAt ?_
    rw [A_one hkn.le]; exact hk0.ne'
  have h1 : omg n k 1 = 0 := by unfold omg; rw [A_one hkn.le]; simp
  have h2 : ∀ᶠ q in 𝓝[<] (1 : ℝ), omg n k q < Uy n k (1 / 2) / k := by
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
    rw [h1]; positivity
  obtain ⟨q, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  have hq0 : 0 < q := lt_trans (by norm_num) h4.1
  refine ⟨q, ⟨hq0, h4.2⟩, ?_⟩
  have h5 := Uy_strictMono hk hkn ⟨by norm_num, by norm_num⟩ ⟨hq0, h4.2⟩ h4.1
  have h6 : 0 ≤ omg n k q := div_nonneg (mul_nonneg hq0.le (sub_nonneg.2 (A_le hq0.le h4.2.le)))
    (A_pos hk hn1 hq0 h4.2.le).le
  have h7 : k - k / (1 + omg n k q) ≤ k * omg n k q := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hk0.le (mul_nonneg h6 h6)]
  rw [lt_div_iff₀ hk0] at h3
  unfold Rf; linarith

theorem Sf_neg_of_Rf (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hR : 0 ≤ Rf n k q) : Sf n k q < 0 := by
  have hmono : StrictMonoOn (Sf n k) (Set.Ico q 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico q 1) (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨c, -, h1⟩ := Sf_deriv_sign hk hkn (hq.1.trans_le hz.1) hz.2
      exact h1.continuousAt.continuousWithinAt
    · rw [interior_Ico] at hz
      obtain ⟨c, hc, h1⟩ := Sf_deriv_sign hk hkn (hq.1.trans hz.1) hz.2
      rw [h1.deriv]
      exact mul_pos hc (hR.trans_lt (Rf_strictMono hk hkn hq ⟨hq.1.trans hz.1, hz.2⟩ hz.1))
  have hm : (q + 1) / 2 ∈ Set.Ico q 1 := ⟨by linarith [hq.2], by linarith [hq.2]⟩
  refine (hmono ⟨le_rfl, hq.2⟩ hm (by linarith [hq.2])).trans_le ?_
  refine ge_of_tendsto (tendsto_Sf_one hk hkn) ?_
  filter_upwards [Ioo_mem_nhdsLT hm.2] with z hz
  exact (hmono hm ⟨hm.1.trans hz.1.le, hz.2⟩ hz.1).le

/-- `S` crosses zero exactly once, from above. -/
theorem Sf_crossing : ∃ τ ∈ Set.Ioo (0 : ℝ) 1, Sf n k τ = 0 ∧
    (∀ q ∈ Set.Ioo 0 τ, 0 < Sf n k q) ∧ ∀ q ∈ Set.Ioo τ 1, Sf n k q < 0 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨q₁, hq₁, hR⟩ := exists_Rf_nonneg hk hkn
  have h1 := Sf_neg_of_Rf hk hkn hq₁ hR
  obtain ⟨q₀, h2, h3⟩ := ((tendsto_I_zero (n := n) hk).eventually_gt_atTop ((n : ℝ) / k)).and
    (Ioo_mem_nhdsGT hq₁.1) |>.exists
  have hq₀1 : q₀ < 1 := h3.2.trans hq₁.2
  have h4 : 0 < Sf n k q₀ := by
    have h5 := (DAT_mem hk hkn h3.1 hq₀1).2
    have h6 : D n k q₀ * ((n : ℝ) / k) ≤ n / k :=
      mul_le_of_le_one_left (by positivity) (D_le_one h3.1.le hq₀1.le)
    unfold Sf; linarith
  have hcont : ContinuousOn (Sf n k) (Set.Icc q₀ q₁) := fun z hz => by
    obtain ⟨c, -, h5⟩ := Sf_deriv_sign hk hkn (h3.1.trans_le hz.1) (hz.2.trans_lt hq₁.2)
    exact h5.continuousAt.continuousWithinAt
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Ioo' h3.2.le hcont ⟨h1, h4⟩
  have hτI : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h3.1.trans hτ.1, hτ.2.trans hq₁.2⟩
  have hanti : ∀ z ∈ Set.Ioo (0 : ℝ) 1, Rf n k z < 0 → StrictAntiOn (Sf n k) (Set.Ioc 0 z) := by
    intro z hz hRz
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 z) (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨c, -, h5⟩ := Sf_deriv_sign hk hkn hy.1 (hy.2.trans_lt hz.2)
      exact h5.continuousAt.continuousWithinAt
    · rw [interior_Ioc] at hy
      obtain ⟨c, hc, h5⟩ := Sf_deriv_sign hk hkn hy.1 (hy.2.trans hz.2)
      rw [h5.deriv]
      exact mul_neg_of_pos_of_neg hc ((Rf_strictMono hk hkn ⟨hy.1, hy.2.trans hz.2⟩ hz hy.2).trans hRz)
  have hneg : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Sf n k z → Rf n k z < 0 := fun z hz h => by
    by_contra hcon; exact not_lt.2 h (Sf_neg_of_Rf hk hkn hz (not_lt.1 hcon))
  refine ⟨τ, hτI, hτ0, fun q hq => ?_, fun q hq => ?_⟩
  · have := hanti τ hτI (hneg τ hτI hτ0.ge) ⟨hq.1, hq.2.le⟩ ⟨hτI.1, le_rfl⟩ hq.2
    rwa [hτ0] at this
  · by_contra hcon
    push Not at hcon
    have hqI : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτI.1.trans hq.1, hq.2⟩
    have := hanti q hqI (hneg q hqI hcon) ⟨hτI.1, hq.1.le⟩ ⟨hqI.1, le_rfl⟩ hq.1
    rw [hτ0] at this; linarith

end S

end RMUA
