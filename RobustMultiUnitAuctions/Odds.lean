import RobustMultiUnitAuctions.Theorem6

/-!
# The two comparisons with no reserve (Appendix E.2)
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam α q x p : ℝ}

/-! ### Convexity of the width `w` -/

/-- Coefficients of `D/P_{k-1}` in powers of `(1-q)/q`. -/
noncomputable def wc (n k j : ℕ) : ℝ := ((n - 1).choose j : ℝ) / ((n - 1).choose (k - 1) : ℝ)

theorem wc_nonneg (j : ℕ) : 0 ≤ wc n k j := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem binP_div (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) {j : ℕ} (hj : j < k) :
    binP (n - 1) j q / binP (n - 1) (k - 1) q = wc n k j * ((1 - q) / q) ^ (k - 1 - j) := by
  obtain ⟨i, hi⟩ : ∃ i, k - 1 = j + i := ⟨k - 1 - j, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = k - 1 + m := ⟨n - 1 - (k - 1), by omega⟩
  have e1 : k - 1 - j = i := by omega
  have e2 : n - 1 - j = m + i := by omega
  have e3 : n - 1 - (k - 1) = m := by omega
  have h2 : (0 : ℝ) < (n - 1).choose (k - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : (1 - q) ≠ 0 := (sub_pos.2 h1).ne'
  have h4 := h0.ne'
  unfold wc binP
  rw [e1, e2, e3, pow_add (1 - q), div_pow]
  have e4 : q ^ (k - 1) = q ^ j * q ^ i := by rw [hi, pow_add]
  rw [e4]
  field_simp

/-- `w` is a nonnegative combination of `(1-q)((1-q)/q)^i`. -/
theorem wf_eq_sum (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) :
    wf n k q = ∑ j ∈ range k, wc n k j / ((n : ℝ) - k) * ((1 - q) * ((1 - q) / q) ^ (k - 1 - j)) := by
  rw [wf_eq hk hkn h0 h1, D_eq_sum hkn.le hk, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [binP_div hk hkn h0 h1 (Finset.mem_range.1 hj)]; ring

theorem hasDerivAt_term (i : ℕ) (h0 : 0 < q) :
    HasDerivAt (fun q : ℝ => (1 - q) * ((1 - q) / q) ^ i) (-(((1 - q) / q) ^ i * (1 + i / q))) q := by
  have hq := h0.ne'
  have h2 : HasDerivAt (fun q : ℝ => (1 - q) / q) (-(1 / q ^ 2)) q := by
    refine (((hasDerivAt_id q).const_sub 1).div (hasDerivAt_id q) hq).congr_deriv ?_
    simp only [id]; field_simp; ring
  refine (((hasDerivAt_id q).const_sub 1).mul (h2.pow i)).congr_deriv ?_
  simp only [id]
  rcases i with _ | i
  · simp
  · simp only [Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    have e : (1 - q) * (1 / q ^ 2) = (1 - q) / q / q := by field_simp
    generalize hr : (1 - q) / q = r at e ⊢
    rw [pow_succ]
    linear_combination -((i : ℝ) + 1) * r ^ i * e

/-- The derivative of `w`. -/
noncomputable def wfd (n k : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ range k, wc n k j / ((n : ℝ) - k) * (-(((1 - q) / q) ^ (k - 1 - j) * (1 + ((k - 1 - j : ℕ) : ℝ) / q)))

theorem hasDerivAt_wf (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (wf n k) (wfd n k q) q := by
  have h2 : HasDerivAt (fun q => ∑ j ∈ range k, wc n k j / ((n : ℝ) - k) *
      ((1 - q) * ((1 - q) / q) ^ (k - 1 - j))) (wfd n k q) q :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_term (k - 1 - j) h0).const_mul _
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with z hz using wf_eq_sum hk hkn hz.1 hz.2

/-- `w'` is nondecreasing: `w` is convex. -/
theorem wfd_mono (hkn : k < n) : MonotoneOn (wfd n k) (Set.Ioo 0 1) := by
  intro q hq z hz hqz
  have hn : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast hkn)
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (neg_le_neg ?_)
    (div_nonneg (wc_nonneg j) hn.le)
  have h1 : (1 - z) / z ≤ (1 - q) / q := by rw [div_le_div_iff₀ hz.1 hq.1]; nlinarith
  have h2 : 0 ≤ (1 - z) / z := div_nonneg (by linarith [hz.2]) hz.1.le
  have h3 : ((k - 1 - j : ℕ) : ℝ) / z ≤ ((k - 1 - j : ℕ) : ℝ) / q :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq.1 hqz
  have h4 : 0 ≤ ((k - 1 - j : ℕ) : ℝ) / z := div_nonneg (Nat.cast_nonneg _) hz.1.le
  exact mul_le_mul (pow_le_pow_left₀ h2 h1 _) (by linarith) (by linarith) (pow_nonneg (h2.trans h1) _)

theorem wf_convexOn (hk : 1 ≤ k) (hkn : k < n) : ConvexOn ℝ (Set.Ioo 0 1) (wf n k) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo 0 1)
    (fun q hq => (hasDerivAt_wf hk hkn hq.1 hq.2).continuousAt.continuousWithinAt)
    (fun q hq => ?_) ?_
  · rw [interior_Ioo] at hq
    exact (hasDerivAt_wf hk hkn hq.1 hq.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    exact (wfd_mono hkn).congr fun q hq => (hasDerivAt_wf hk hkn hq.1 hq.2).deriv.symm

theorem wf_tangent (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (hqz : q ≤ x) (h1 : x < 1) :
    wf n k q + wfd n k q * (x - q) ≤ wf n k x := by
  have hd : ∀ z ∈ Set.Ico q 1, HasDerivAt (fun z => wf n k z - wfd n k q * (z - q))
      (wfd n k z - wfd n k q) z := fun z hz => by
    refine ((hasDerivAt_wf hk hkn (h0.trans_le hz.1) hz.2).sub
      (((hasDerivAt_id z).sub_const q).const_mul (wfd n k q))).congr_deriv ?_
    simp
  have hm : MonotoneOn (fun z => wf n k z - wfd n k q * (z - q)) (Set.Ico q 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico q 1)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt) (fun z hz => ?_) fun z hz => ?_ <;>
      rw [interior_Ico] at hz
    · exact (hd z ⟨hz.1.le, hz.2⟩).differentiableAt.differentiableWithinAt
    · rw [(hd z ⟨hz.1.le, hz.2⟩).deriv, sub_nonneg]
      exact wfd_mono hkn ⟨h0, hqz.trans_lt h1⟩ ⟨h0.trans hz.1, hz.2⟩ hz.1.le
  have := hm ⟨le_rfl, hqz.trans_lt h1⟩ ⟨hqz, h1⟩ hqz
  simp only [sub_self, mul_zero, sub_zero] at this
  linarith

theorem dD_mul_wf (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) : dD n k q * wf n k q = D n k q := by
  have := (dD_pos hk hkn h0 h1).ne'
  unfold wf; field_simp

/-- `D w ≤ L(1-w')`, the integrated tangent inequality. -/
theorem D_mul_wf_le (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) :
    D n k q * wf n k q ≤ L n k q * (1 - wfd n k q) := by
  set c := wfd n k q
  set Ψ : ℝ → ℝ := fun z => L n k z * (1 - c) - D n k z * (wf n k q + c * (z - q))
  have hd : ∀ z, HasDerivAt Ψ (-D n k z + dD n k z * (wf n k q + c * (z - q))) z := fun z => by
    refine (((hasDerivAt_L z).mul_const (1 - c)).sub ((hasDerivAt_D hk z).mul
      ((((hasDerivAt_id z).sub_const q).const_mul c).const_add (wf n k q)))).congr_deriv ?_
    simp only [id]; ring
  have hanti : AntitoneOn Ψ (Set.Icc q 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc q 1) (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(hd z).deriv, ← dD_mul_wf hk hkn (h0.trans hz.1) hz.2]
    have := mul_le_mul_of_nonneg_left (wf_tangent hk hkn h0 hz.1.le hz.2) (dD_pos hk hkn (h0.trans hz.1) hz.2).le
    linarith
  have := hanti ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1.le
  simp only [Ψ, L_one, D_one hkn, sub_self, mul_zero, add_zero, zero_mul] at this
  linarith

/-- `h/ζ=L/(Dw)`. -/
theorem h_div_zeta (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) :
    h n k q / zeta n k q = L n k q / (D n k q * wf n k q) := by
  have hL := (L_pos (n := n) hk h0.le h1).ne'
  have hD := (D_pos (n := n) hk h0.le h1).ne'
  have hd := (dD_pos hk hkn h0 h1).ne'
  have h2 : h n k q = q * dD n k q / D n k q := by rw [dD_eq hk hkn h0 h1]; field_simp
  rw [h2]; unfold zeta wf; field_simp

theorem h_div_zeta_mono (hk : 1 ≤ k) (hkn : k < n) :
    MonotoneOn (fun q => h n k q / zeta n k q) (Set.Ioo 0 1) := by
  have hw : ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 < wf n k q := fun q hq =>
    div_pos (D_pos hk hq.1.le hq.2) (dD_pos hk hkn hq.1 hq.2)
  have hd : ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun q => L n k q / (D n k q * wf n k q))
      (D n k q * (L n k q * (1 - wfd n k q) - D n k q * wf n k q) / (D n k q * wf n k q) ^ 2) q :=
    fun q hq => by
      have hD := D_pos (n := n) hk hq.1.le hq.2
      refine ((hasDerivAt_L q).div ((hasDerivAt_D hk q).mul (hasDerivAt_wf hk hkn hq.1 hq.2))
        (mul_pos hD (hw q hq)).ne').congr_deriv ?_
      have := dD_mul_wf hk hkn hq.1 hq.2
      simp only [Pi.mul_apply]
      congr 1
      linear_combination (L n k q) * this
  refine MonotoneOn.congr ?_ fun q hq => (h_div_zeta hk hkn hq.1 hq.2).symm
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
    (fun q hq => ?_) fun q hq => ?_ <;> rw [interior_Ioo] at hq
  · exact (hd q hq).differentiableAt.differentiableWithinAt
  · rw [(hd q hq).deriv]
    exact div_nonneg (mul_nonneg (D_pos hk hq.1.le hq.2).le
      (sub_nonneg.2 (D_mul_wf_le hk hkn hq.1 hq.2))) (sq_nonneg _)

theorem zeta_div_h_anti (hk : 1 ≤ k) (hkn : k < n) :
    AntitoneOn (fun q => zeta n k q / h n k q) (Set.Ioo 0 1) := by
  intro q hq z hz hqz
  have e : ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 < h n k q / zeta n k q := fun q hq => by
    have h1 := h_pos hk hkn hq.1 hq.2
    exact div_pos h1 (h1.trans (h_lt_zeta hk hkn hq.1 hq.2))
  have := one_div_le_one_div_of_le (e q hq) (h_div_zeta_mono hk hkn hq hz hqz)
  beta_reduce at this ⊢
  rwa [one_div_div, one_div_div] at this

/-! ### The odds of the no-reserve zero -/

/-- The floor `a(λ)` at which the no-reserve value at weight `λ` is zero, from (E-4). -/
noncomputable def aOf (n k : ℕ) (lam : ℝ) : ℝ :=
  B n k lam (pZero n k lam) / (B n k lam (pZero n k lam) + k * (1 - lam))

section
variable (hk : 1 ≤ k) (hkn : k < n)
include hk hkn

theorem pZero_h (hp : p ∈ Set.Ioo (0 : ℝ) 1) : pZero n k (h n k p) = p := by
  have hs := pZero_spec hk hkn (h_pos hk hkn hp.1 hp.2)
  exact (h_strictMonoOn hk hkn).injOn ⟨hs.1.1.le, hs.1.2⟩ ⟨hp.1.le, hp.2⟩ hs.2

theorem B_pZero_pos (hlam : 0 < lam) : 0 < B n k lam (pZero n k lam) := by
  have := B_lt hk hkn hlam (q := 0) ⟨le_rfl, zero_le_one⟩ (pZero_spec hk hkn hlam).1.1.ne
  rwa [B_zero] at this

theorem pZero_lt_iff (hlam : 0 < lam) (hα : 0 < α) : pZero n k lam < pZero n k α ↔ lam < α := by
  have h1 := pZero_spec hk hkn hlam
  have h2 := pZero_spec hk hkn hα
  conv_rhs => rw [← h1.2, ← h2.2]
  exact ((h_strictMonoOn hk hkn).lt_iff_lt ⟨h1.1.1.le, h1.1.2⟩ ⟨h2.1.1.le, h2.1.2⟩).symm

/-- `B(π₀)/λ=max{A-C/λ}` increases strictly in `λ`. -/
theorem B_div_strictMono (hlam : 0 < lam) (h : lam < α) :
    B n k lam (pZero n k lam) / lam < B n k α (pZero n k α) / α := by
  have hα := hlam.trans h
  have hp := (pZero_spec hk hkn hlam).1
  have h1 := B_le hk hkn hα (q := pZero n k lam) ⟨hp.1.le, hp.2.le⟩
  have h2 := C_pos hk hkn hp.1 hp.2
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right h1 hα.le)
  rw [div_lt_div_iff₀ hlam hα]
  unfold B; nlinarith

theorem aOf_mem (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) : aOf n k lam ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 := B_pZero_pos hk hkn hlam.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : 0 < k * (1 - lam) := mul_pos hk' (sub_pos.2 hlam.2)
  exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- `V_a(λ,a)=0` exactly at `a=aOf(λ)`; this is (E-4). -/
theorem Va_eq_zero_iff (hlam : 0 < lam) : Va n k lam a = 0 ↔ a = aOf n k lam := by
  have h1 := slope_pos hk hkn hlam
  rw [Va_eq_line hk hkn hlam, aOf, eq_div_iff h1.ne', sub_eq_zero, eq_comm]

/-- Along the no-reserve zero, `a` increases strictly with `λ`. -/
theorem aOf_strictMono : StrictMonoOn (aOf n k) (Set.Ioo 0 1) := by
  intro l hl m hm hlm
  have h1 := B_div_strictMono hk hkn hl.1 hlm
  have b1 := B_pZero_pos hk hkn hl.1
  have b2 := B_pZero_pos hk hkn hm.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have c1 : 0 < k * (1 - l) := mul_pos hk' (sub_pos.2 hl.2)
  have c2 : 0 < k * (1 - m) := mul_pos hk' (sub_pos.2 hm.2)
  rw [div_lt_div_iff₀ hl.1 hm.1] at h1
  have h2 : B n k l (pZero n k l) < B n k m (pZero n k m) :=
    lt_of_mul_lt_mul_right (h1.trans (mul_lt_mul_of_pos_left hlm b2)) hm.1.le
  unfold aOf
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos b1 (mul_pos hk' (sub_pos.2 hlm)), mul_pos (sub_pos.2 h2) c1]

/-- `a` runs over all of `(0,1)`. -/
theorem aOf_surj (ha : a ∈ Set.Ioo (0 : ℝ) 1) : ∃ l ∈ Set.Ioo (0 : ℝ) 1, aOf n k l = a := by
  obtain ⟨α, hα, hz, -⟩ := ratio_zero (𝓒 := noReserve n k a 1) ha.1 ha.2.le hk hkn.le
    subset_rfl (value_one_pos hk hkn ha.1.le ha.2)
  rw [noReserve_value hk hkn hα.1 ha.1.le ha.2, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
    Va_eq_zero_iff hk hkn hα.1] at hz
  exact ⟨α, hα, hz.symm⟩

/-- First entry of (E-5). -/
theorem odds_aOf (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    aOf n k lam / (1 - aOf n k lam) / lam = B n k lam (pZero n k lam) / (k * lam * (1 - lam)) := by
  have h1 := B_pZero_pos hk hkn hlam.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : 0 < k * (1 - lam) := mul_pos hk' (sub_pos.2 hlam.2)
  have h3 : B n k lam (pZero n k lam) + k * (1 - lam) ≠ 0 := by positivity
  have h4 : 1 - aOf n k lam = k * (1 - lam) / (B n k lam (pZero n k lam) + k * (1 - lam)) := by
    unfold aOf; field_simp; ring
  rw [h4]; unfold aOf
  have h5 := hlam.1.ne'
  have h6 := (sub_pos.2 hlam.2).ne'
  field_simp

/-- Second entry of (E-5). -/
theorem odds_aZero (hlam : 0 < lam) :
    aZero n k lam / (1 - aZero n k lam) / lam = zeta n k (pZero n k lam) / h n k (pZero n k lam) := by
  have hp := pZero_spec hk hkn hlam
  have hL := (L_pos (n := n) hk hp.1.1.le hp.1.2)
  have hD := (D_pos (n := n) hk hp.1.1.le hp.1.2)
  have hg := gg_pos (n := n) hk hkn hp.1.1 hp.1.2.le
  have h1 : 1 - aZero n k lam = L n k (pZero n k lam) / D n k (pZero n k lam) / gg n k (pZero n k lam) := by
    unfold aZero; rw [eq_div_iff hg.ne', sub_mul, div_mul_cancel₀ _ hg.ne']; unfold gg; ring
  rw [h1, hp.2]
  unfold aZero zeta
  field_simp

/-- Third entry of (E-5). -/
theorem odds_aS (hlam : 0 < lam) :
    aS n k lam / (1 - aS n k lam) / lam =
      ((n : ℝ) - k + 1) * D n k (pZero n k lam) / (((n : ℝ) - k) * binP (n - 1) (k - 1) (pZero n k lam)) := by
  have hp := pZero_spec hk hkn hlam
  set p := pZero n k lam with hpdef
  have hg := hp.1.1.trans (lt_gj_last hk hkn hp.1.2)
  have hn : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast hkn)
  have h1p := sub_pos.2 hp.1.2
  have h1 : 1 - aS n k lam = (1 - p) / (n - k + 1) / gj n k (k - 1) p := by
    unfold aS; rw [← hpdef, eq_div_iff hg.ne', sub_mul, div_mul_cancel₀ _ hg.ne', gj_last hk]; ring
  have h2 := h_div_odds hk hkn hp.1.1 hp.1.2
  rw [hp.2] at h2
  have hD := D_pos (n := n) hk hp.1.1.le hp.1.2
  have hP := binP_pos (by omega : k - 1 ≤ n - 1) hp.1.1 hp.1.2
  have hp0 := hp.1.1
  have hnk : (0 : ℝ) < n - k + 1 := by linarith
  have h3 : p / ((1 - p) * lam) = D n k p / ((n - k) * binP (n - 1) (k - 1) p) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp at h2
    linear_combination -h2
  rw [h1]
  unfold aS
  rw [← hpdef]
  have h4 : p / gj n k (k - 1) p / ((1 - p) / (n - k + 1) / gj n k (k - 1) p) / lam =
      (n - k + 1) * (p / ((1 - p) * lam)) := by field_simp
  rw [h4, h3]; ring

/-- The first expression in (E-5) increases strictly in `λ`. -/
theorem odds_strictMono : StrictMonoOn (fun l => B n k l (pZero n k l) / (k * l * (1 - l))) (Set.Ioo 0 1) := by
  intro l hl m hm hlm
  have h1 := B_div_strictMono hk hkn hl.1 hlm
  have b1 := div_pos (B_pZero_pos hk hkn hl.1) hl.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have c1 : 0 < k * (1 - l) := mul_pos hk' (sub_pos.2 hl.2)
  have c2 : 0 < k * (1 - m) := mul_pos hk' (sub_pos.2 hm.2)
  have e : ∀ l : ℝ, B n k l (pZero n k l) / (k * l * (1 - l)) = B n k l (pZero n k l) / l / (k * (1 - l)) :=
    fun l => by rw [div_div]; congr 1; ring
  beta_reduce
  rw [e, e]
  exact div_lt_div₀ h1 (by nlinarith) (b1.trans h1).le c2

/-- One crossing: if `φ` is positive, nonincreasing and continuous on `(0,1)`, then
`φ(π₀(λ)) ≤ B(π₀)/(kλ(1-λ))` holds exactly from one weight on. -/
theorem one_crossing {φ : ℝ → ℝ} (hpos : ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < φ p)
    (hanti : AntitoneOn φ (Set.Ioo 0 1)) (hcont : ContinuousOn φ (Set.Ioo 0 1)) :
    ∃ m ∈ Set.Ioo (0 : ℝ) 1, ∀ l ∈ Set.Ioo (0 : ℝ) 1,
      (φ (pZero n k l) ≤ B n k l (pZero n k l) / (k * l * (1 - l)) ↔ m ≤ l) ∧
      (φ (pZero n k l) = B n k l (pZero n k l) / (k * l * (1 - l)) ↔ l = m) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb := pZero_spec hk hkn one_pos
  set pb := pZero n k 1
  -- work in the variable `p`
  set E : ℝ → ℝ := fun p => A n k p - C n k p / h n k p - φ p * (k * (1 - h n k p))
  have hEc : ContinuousOn E (Set.Ioo 0 1) := by
    have hh : ContinuousOn (h n k) (Set.Ioo 0 1) := (continuousOn_h (n := n) hk).mono fun p hp => ⟨hp.1.le, hp.2⟩
    exact (continuous_A.continuousOn.sub (continuous_C.continuousOn.div hh
      fun p hp => (h_pos hk hkn hp.1 hp.2).ne')).sub
      (hcont.mul (continuousOn_const.mul (continuousOn_const.sub hh)))
  have hE1 : 0 < E pb := by
    simp only [E]; rw [hb.2, div_one, A_sub_C, sub_self, mul_zero, mul_zero, sub_zero]
    exact mul_pos (mul_pos hn hb.1.1) (D_pos hk hb.1.1.le hb.1.2)
  obtain ⟨p₁, hp₁, hE0⟩ : ∃ p₁ ∈ Set.Ioo 0 pb, E p₁ < 0 := by
    have hc := hpos (pb / 2) ⟨by linarith [hb.1.1], by linarith [hb.1.1, hb.1.2]⟩
    set c := φ (pb / 2)
    have hl : Tendsto (fun p => A n k p - c * (k * (1 - h n k p))) (𝓝[>] 0) (𝓝 (0 - c * (k * (1 - 0)))) := by
      have t1 : Tendsto (A n k) (𝓝[>] 0) (𝓝 0) := by
        have := (continuous_A (n := n) (k := k)).tendsto 0
        rw [A_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (h n k) (𝓝[>] 0) (𝓝 0) := by
        have := (continuousOn_h (n := n) hk) 0 ⟨le_rfl, one_pos⟩
        unfold ContinuousWithinAt at this
        rw [h_zero hk] at this
        refine this.mono_left (nhdsWithin_le_iff.2 ?_)
        filter_upwards [Ioo_mem_nhdsGT one_pos] with z hz using ⟨hz.1.le, hz.2⟩
      exact t1.sub (((t2.const_sub 1).const_mul (k : ℝ)).const_mul c)
    have hneg : 0 - c * ((k : ℝ) * (1 - 0)) < 0 := by have := mul_pos hc hk'; linarith
    obtain ⟨p, h1, h2⟩ := ((hl.eventually_lt_const hneg).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < pb / 2 by linarith [hb.1.1]))).exists
    have hp1 : p < pb := by linarith [h2.2, hb.1.1]
    refine ⟨p, ⟨h2.1, hp1⟩, ?_⟩
    have h3 := hanti ⟨h2.1, hp1.trans hb.1.2⟩ ⟨by linarith [hb.1.1], by linarith [hb.1.1, hb.1.2]⟩ h2.2.le
    have h4 : h n k p < 1 := by
      rw [← hb.2]; exact h_strictMonoOn hk hkn ⟨h2.1.le, hp1.trans hb.1.2⟩ ⟨hb.1.1.le, hb.1.2⟩ hp1
    have h5 : 0 ≤ C n k p / h n k p := div_nonneg (C_nonneg h2.1.le (hp1.trans hb.1.2).le)
      (h_pos hk hkn h2.1 (hp1.trans hb.1.2)).le
    have h6 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hk'.le (sub_pos.2 h4).le)
    simp only [E]; linarith
  obtain ⟨ps, hps, hEs⟩ := intermediate_value_Ioo hp₁.2.le
    (hEc.mono fun z hz => ⟨hp₁.1.trans_le hz.1, hz.2.trans_lt hb.1.2⟩) ⟨hE0, hE1⟩
  have hpsI : ps ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp₁.1.trans hps.1, hps.2.trans hb.1.2⟩
  set m := h n k ps
  have hm0 : 0 < m := h_pos hk hkn hpsI.1 hpsI.2
  have hm1 : m < 1 := by
    rw [← hb.2]; exact h_strictMonoOn hk hkn ⟨hpsI.1.le, hpsI.2⟩ ⟨hb.1.1.le, hb.1.2⟩ hps.2
  have hpm : pZero n k m = ps := pZero_h hk hkn hpsI
  have heq : φ (pZero n k m) = B n k m (pZero n k m) / (k * m * (1 - m)) := by
    have h1m := sub_pos.2 hm1
    rw [hpm, eq_div_iff (by positivity)]
    have h2 : A n k ps - C n k ps / m - φ ps * (k * (1 - m)) = 0 := hEs
    have h3 : C n k ps / m * m = C n k ps := div_mul_cancel₀ _ hm0.ne'
    unfold B
    linear_combination -m * h2 - h3
  refine ⟨m, ⟨hm0, hm1⟩, fun l hl => ?_⟩
  have pl := (pZero_spec hk hkn hl.1).1
  have pm := (pZero_spec hk hkn hm0).1
  have hodds := odds_strictMono (n := n) hk hkn
  have lt1 : l < m → B n k l (pZero n k l) / (k * l * (1 - l)) < φ (pZero n k l) := fun hlt => by
    have h1 := hodds hl ⟨hm0, hm1⟩ hlt
    beta_reduce at h1
    rw [← heq] at h1
    exact h1.trans_le (hanti pl pm ((pZero_lt_iff hk hkn hl.1 hm0).2 hlt).le)
  have lt2 : m < l → φ (pZero n k l) < B n k l (pZero n k l) / (k * l * (1 - l)) := fun hlt => by
    have h1 := hodds ⟨hm0, hm1⟩ hl hlt
    beta_reduce at h1
    rw [← heq] at h1
    exact (hanti pm pl ((pZero_lt_iff hk hkn hm0 hl.1).2 hlt).le).trans_lt h1
  rcases lt_trichotomy l m with h1 | h1 | h1
  · exact ⟨⟨fun h2 => absurd h2 (not_le.2 (lt1 h1)), fun h2 => absurd h1 (not_lt.2 h2)⟩,
      ⟨fun h2 => absurd h2 (lt1 h1).ne', fun h2 => absurd h2 h1.ne⟩⟩
  · rw [h1]; exact ⟨⟨fun _ => le_rfl, fun _ => heq.le⟩, ⟨fun _ => rfl, fun _ => heq⟩⟩
  · exact ⟨⟨fun _ => h1.le, fun _ => (lt2 h1).le⟩,
      ⟨fun h2 => absurd h2 (lt2 h1).ne, fun h2 => absurd h2 h1.ne'⟩⟩

theorem odds_mono_iff {x y l : ℝ} (hx : x < 1) (hy : y < 1) (hl : 0 < l) :
    (x / (1 - x) / l ≤ y / (1 - y) / l ↔ x ≤ y) ∧ (x / (1 - x) / l = y / (1 - y) / l ↔ x = y) := by
  have h1 := sub_pos.2 hx
  have h2 := sub_pos.2 hy
  constructor
  · rw [div_le_div_iff_of_pos_right hl, div_le_div_iff₀ h1 h2]
    constructor <;> intro h <;> linarith
  · rw [div_left_inj' hl.ne', div_eq_div_iff h1.ne' h2.ne']
    constructor <;> intro h <;> linarith

/-- The no-reserve zero crosses `a₀` once. -/
theorem crossing_aZero : ∃ m ∈ Set.Ioo (0 : ℝ) 1, ∀ l ∈ Set.Ioo (0 : ℝ) 1,
    (aZero n k l ≤ aOf n k l ↔ m ≤ l) ∧ (aZero n k l = aOf n k l ↔ l = m) := by
  have hz : ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < zeta n k p := fun p hp =>
    (h_pos hk hkn hp.1 hp.2).trans (h_lt_zeta hk hkn hp.1 hp.2)
  obtain ⟨m, hm, H⟩ := one_crossing (n := n) hk hkn (φ := fun q => zeta n k q / h n k q)
    (fun p hp => div_pos (hz p hp) (h_pos hk hkn hp.1 hp.2)) (zeta_div_h_anti hk hkn)
    (((zeta_continuousOn hk).mono fun p hp => ⟨hp.1.le, hp.2⟩).div
      ((continuousOn_h hk).mono fun p hp => ⟨hp.1.le, hp.2⟩) fun p hp => (h_pos hk hkn hp.1 hp.2).ne')
  refine ⟨m, hm, fun l hl => ?_⟩
  have h1 := H l hl
  beta_reduce at h1
  rw [← odds_aZero hk hkn hl.1, ← odds_aOf hk hkn hl] at h1
  have h2 := odds_mono_iff (n := n) hk hkn (aZero_order (n := n) hk hkn hl.1).2.2.2 (aOf_mem (n := n) hk hkn hl).2 hl.1
  rwa [h2.1, h2.2] at h1

/-- The no-reserve zero crosses `a_s` once. -/
theorem crossing_aS : ∃ m ∈ Set.Ioo (0 : ℝ) 1, ∀ l ∈ Set.Ioo (0 : ℝ) 1,
    (aS n k l ≤ aOf n k l ↔ m ≤ l) ∧ (aS n k l = aOf n k l ↔ l = m) := by
  have hn : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast hkn)
  have hP : ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < binP (n - 1) (k - 1) p := fun p hp =>
    binP_pos (by omega) hp.1 hp.2
  have hPc : Continuous (binP (n - 1) (k - 1)) := by unfold binP; fun_prop
  have hanti : AntitoneOn (fun p => ((n : ℝ) - k + 1) * D n k p / (((n : ℝ) - k) * binP (n - 1) (k - 1) p))
      (Set.Ioo 0 1) := by
    intro p hp z hz hpz
    have := D_div_antitone hk hkn hp hz hpz
    beta_reduce at this ⊢
    rw [mul_div_mul_comm, mul_div_mul_comm]
    exact mul_le_mul_of_nonneg_left this (div_nonneg (by linarith) hn.le)
  obtain ⟨m, hm, H⟩ := one_crossing (n := n) hk hkn
    (φ := fun p => ((n : ℝ) - k + 1) * D n k p / (((n : ℝ) - k) * binP (n - 1) (k - 1) p))
    (fun p hp => div_pos (mul_pos (by linarith) (D_pos hk hp.1.le hp.2)) (mul_pos hn (hP p hp)))
    hanti
    ((continuous_const.mul continuous_D).continuousOn.div (continuous_const.mul hPc).continuousOn
      fun p hp => (mul_pos hn (hP p hp)).ne')
  refine ⟨m, hm, fun l hl => ?_⟩
  have h1 := H l hl
  beta_reduce at h1
  rw [← odds_aS hk hkn hl.1, ← odds_aOf hk hkn hl] at h1
  have h2 := odds_mono_iff (n := n) hk hkn (aS_order (n := n) hk hkn hl.1).2.1 (aOf_mem (n := n) hk hkn hl).2 hl.1
  rwa [h2.1, h2.2] at h1

end

end RMUA
