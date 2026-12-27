import RobustMultiUnitAuctions.Theorem4

/-!
# A deterministic reserve: scalar facts (Section 5.1)

`wf` is the width `w` of (C-2), `zeta` is `ζ(q)=qD(q)/L(q)`, `qf`, `tf`, `Vf`, `aF` are the constants
of Theorem 3, and `JJ` is the bound `max_q φ(t,q)` of (C-1).
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam p q t s : ℝ}

/-! ### The width -/

/-- `w(q)=D(q)/(-D'(q))` (C-2). -/
noncomputable def wf (n k : ℕ) (q : ℝ) : ℝ := D n k q / dD n k q

theorem one_sub_mul_dD (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) :
    (1 - q) * dD n k q = ((n : ℝ) - k) * binP (n - 1) (k - 1) q := by
  have h1 := q_mul_dD hk hkn q
  have h2 := binP_step (n - 1) (k - 1) q
  have e1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [hk]; ring
  have e2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [(by omega : 1 ≤ n)]; ring
  rw [show k - 1 + 1 = k by omega, e1, e2] at h2
  refine mul_left_cancel₀ h0.ne' ?_
  linear_combination (1 - q) * h1 + h2

/-- The second expression in (C-2). -/
theorem wf_eq (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) :
    wf n k q = (1 - q) / ((n : ℝ) - k) * (D n k q / binP (n - 1) (k - 1) q) := by
  have e := one_sub_mul_dD hk hkn h0
  have hd := (dD_pos hk hkn h0 h1).ne'
  have hp := (binP_pos (by omega : k - 1 ≤ n - 1) h0 h1).ne'
  have hn : (n : ℝ) - k ≠ 0 := (sub_pos.2 (by exact_mod_cast hkn)).ne'
  unfold wf
  field_simp
  linear_combination -(D n k q) * e

/-- `D/P_{k-1}` is nonincreasing. -/
theorem D_div_antitone (hk : 1 ≤ k) (hkn : k < n) :
    AntitoneOn (fun q => D n k q / binP (n - 1) (k - 1) q) (Set.Ioo 0 1) := by
  intro q hq z hz hqz
  have p1 := binP_pos (by omega : k - 1 ≤ n - 1) hq.1 hq.2
  have p2 := binP_pos (by omega : k - 1 ≤ n - 1) hz.1 hz.2
  beta_reduce
  rw [div_le_div_iff₀ p2 p1, D_eq_sum hkn.le hk, D_eq_sum hkn.le hk, sum_mul, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ k - 1 := by have := Finset.mem_range.1 hj; omega
  rcases eq_or_lt_of_le hj' with h | h
  · rw [h]; linarith
  · have := binP_mlr hq.1.le hqz hz.2.le h (by omega : k - 1 ≤ n - 1); linarith

/-- `w` decreases strictly. -/
theorem wf_strictAnti (hk : 1 ≤ k) (hkn : k < n) : StrictAntiOn (wf n k) (Set.Ioo 0 1) := by
  intro q hq z hz hqz
  rw [wf_eq hk hkn hq.1 hq.2, wf_eq hk hkn hz.1 hz.2]
  have h1 := D_div_antitone hk hkn hq hz hqz.le
  have hn : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast hkn)
  have h2 : (1 - z) / ((n : ℝ) - k) < (1 - q) / (n - k) := div_lt_div_of_pos_right (by linarith) hn
  have h3 : 0 < D n k q / binP (n - 1) (k - 1) q :=
    div_pos (D_pos hk hq.1.le hq.2) (binP_pos (by omega) hq.1 hq.2)
  have h4 : 0 ≤ (1 - z) / ((n : ℝ) - k) := div_nonneg (by linarith [hz.2]) hn.le
  calc _ ≤ (1 - z) / ((n : ℝ) - k) * (D n k q / binP (n - 1) (k - 1) q) :=
        mul_le_mul_of_nonneg_left h1 h4
    _ < _ := mul_lt_mul_of_pos_right h2 h3

/-- `L(q)/D(q)=E[w(Q) | Q>q]`, where `Q` has density `-D'`. -/
theorem L_div_D_eq_average (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) :
    L n k q / D n k q = (∫ z in q..1, wf n k z * dD n k z) / D n k q := by
  congr 1
  unfold L
  rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h1.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have := (dD_pos hk hkn (h0.trans hz.1) hz.2).ne'
  unfold wf; field_simp

/-- `L/D<w`. -/
theorem L_lt (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) :
    L n k q < wf n k q * D n k q := by
  have e : wf n k q * D n k q = ∫ z in q..1, wf n k q * dD n k z := by
    rw [intervalIntegral.integral_const_mul, integral_dD hk hkn]
  rw [e]; unfold L
  have hlt : ∀ z ∈ Set.Ioo q 1, D n k z < wf n k q * dD n k z := fun z hz => by
    have h2 := wf_strictAnti hk hkn ⟨h0, h1⟩ ⟨h0.trans hz.1, hz.2⟩ hz.1
    have h3 := dD_pos hk hkn (h0.trans hz.1) hz.2
    have h4 : D n k z = wf n k z * dD n k z := by unfold wf; field_simp
    rw [h4]; exact mul_lt_mul_of_pos_right h2 h3
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h1
    continuous_D.continuousOn (continuous_dD.const_mul _).continuousOn (fun z hz => ?_)
    ⟨(q + 1) / 2, ⟨by linarith, by linarith⟩, hlt _ ⟨by linarith, by linarith⟩⟩
  rcases eq_or_lt_of_le hz.2 with h2 | h2
  · rw [h2, D_one hkn]
    exact mul_nonneg (div_nonneg (D_nonneg h0.le h1.le) (dD_pos hk hkn h0 h1).le)
      (by unfold dD; exact mul_nonneg (Nat.cast_nonneg _) (binP_nonneg zero_le_one le_rfl))
  · exact (hlt z ⟨hz.1, h2⟩).le

/-! ### The function `ζ` -/

/-- `ζ(q)=qD(q)/L(q)`. -/
noncomputable def zeta (n k : ℕ) (q : ℝ) : ℝ := q * D n k q / L n k q

theorem h_lt_zeta (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) : h n k q < zeta n k q := by
  have hL := L_pos (n := n) hk h0.le h1
  have hD := D_pos (n := n) hk h0.le h1
  have hd := dD_pos hk hkn h0 h1
  have e := dD_eq hk hkn h0 h1
  have h2 := L_lt hk hkn h0 h1
  unfold zeta
  rw [lt_div_iff₀ hL]
  have e2 : h n k q = q * dD n k q / D n k q := by rw [e]; field_simp
  unfold wf at h2
  rw [e2, div_mul_eq_mul_div, div_lt_iff₀ hD]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hd] at h2
  nlinarith

theorem hasDerivAt_zeta (hk : 1 ≤ k) (hkn : k < n) (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (zeta n k) (zeta n k q * (1 + zeta n k q - h n k q) / q) q := by
  have hL := (L_pos (n := n) hk h0.le h1).ne'
  refine (((hasDerivAt_id q).mul (hasDerivAt_D hk q)).div (hasDerivAt_L q) hL).congr_deriv ?_
  rw [dD_eq hk hkn h0 h1]
  simp only [id, Pi.mul_apply]
  unfold zeta
  field_simp
  ring

theorem zeta_zero : zeta n k 0 = 0 := by unfold zeta; simp

theorem zeta_continuousOn (hk : 1 ≤ k) : ContinuousOn (zeta n k) (Set.Ico 0 1) :=
  (continuousOn_id.mul continuous_D.continuousOn).div continuous_L.continuousOn
    fun _ hq => (L_pos hk hq.1 hq.2).ne'

theorem zeta_strictMono (hk : 1 ≤ k) (hkn : k < n) : StrictMonoOn (zeta n k) (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (zeta_continuousOn hk) fun q hq => ?_
  rw [interior_Ico] at hq
  rw [(hasDerivAt_zeta hk hkn hq.1 hq.2).deriv]
  have h1 := h_lt_zeta hk hkn hq.1 hq.2
  have h2 := h_pos hk hkn hq.1 hq.2
  exact div_pos (mul_pos (h2.trans h1) (by linarith)) hq.1

/-- There is a unique `q_f∈(0,π₀)` with `ζ(q_f)=λ`. -/
theorem existsUnique_qf (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    ∃! q, q ∈ Set.Ioo 0 (pZero n k lam) ∧ zeta n k q = lam := by
  have hp := pZero_spec hk hkn hlam
  have h1 := h_lt_zeta hk hkn hp.1.1 hp.1.2
  rw [hp.2] at h1
  have hsub : Set.Icc 0 (pZero n k lam) ⊆ Set.Ico 0 1 := fun z hz => ⟨hz.1, hz.2.trans_lt hp.1.2⟩
  obtain ⟨q, hq, he⟩ := intermediate_value_Ioo hp.1.1.le ((zeta_continuousOn (n := n) hk).mono hsub)
    (by rw [zeta_zero]; exact ⟨hlam, h1⟩ : lam ∈ Set.Ioo (zeta n k 0) (zeta n k (pZero n k lam)))
  refine ⟨q, ⟨hq, he⟩, fun z hz => ?_⟩
  exact (zeta_strictMono hk hkn).injOn (hsub ⟨hz.1.1.le, hz.1.2.le⟩) (hsub ⟨hq.1.le, hq.2.le⟩)
    (hz.2.trans he.symm)

open Classical in
/-- `q_f`. -/
noncomputable def qf (n k : ℕ) (lam : ℝ) : ℝ :=
  if H : ∃ q, q ∈ Set.Ioo 0 (pZero n k lam) ∧ zeta n k q = lam then H.choose else 0

theorem qf_spec (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    qf n k lam ∈ Set.Ioo 0 (pZero n k lam) ∧ zeta n k (qf n k lam) = lam := by
  have H := (existsUnique_qf hk hkn hlam).exists
  unfold qf; rw [dif_pos H]; exact H.choose_spec

/-- The reserve `t_f` of Proposition C-1. -/
noncomputable def tf (n k : ℕ) (lam : ℝ) : ℝ :=
  (lam - h n k (qf n k lam)) / (1 + lam - h n k (qf n k lam))
/-- The value `V_f` of Proposition C-1. -/
noncomputable def Vf (n k : ℕ) (lam : ℝ) : ℝ := lam * k - A n k (qf n k lam)
/-- The cutoff `a_f` of Proposition C-1. -/
noncomputable def aF (n k : ℕ) (lam : ℝ) : ℝ :=
  (B n k lam (pZero n k lam) - Vf n k lam) / (B n k lam (pZero n k lam) + k * (1 - lam))

/-- `φ(t,q)`, the affine function of the price `t` indexed by `q` in (C-1). -/
noncomputable def fline (n k : ℕ) (lam t q : ℝ) : ℝ :=
  lam * k * t + ((1 - t) * B n k lam q - t * A n k q)

/-- `max_{0≤q≤1} φ(t,q)` with `φ(t,q)=λkt+(1-t)B(q)-tA(q)`, the function `fline` (C-1). -/
noncomputable def JJ (n k : ℕ) (lam t : ℝ) : ℝ :=
  lam * k * t + sSup ((fun q => (1 - t) * B n k lam q - t * A n k q) '' Set.Icc 0 1)

theorem continuous_B : Continuous (B n k lam) := (continuous_A.const_mul _).sub continuous_C

theorem fline_continuous : Continuous fun q => (1 - t) * B n k lam q - t * A n k q :=
  (continuous_B.const_mul _).sub (continuous_A.const_mul _)

theorem fline_le_JJ (hq : q ∈ Set.Icc (0 : ℝ) 1) : fline n k lam t q ≤ JJ n k lam t := by
  unfold fline JJ
  have := le_csSup (isCompact_Icc.image fline_continuous).bddAbove
    (Set.mem_image_of_mem (fun q => (1 - t) * B n k lam q - t * A n k q) hq)
  linarith

theorem JJ_attained : ∃ q ∈ Set.Icc (0 : ℝ) 1, JJ n k lam t = fline n k lam t q := by
  obtain ⟨q, hq, he⟩ := (isCompact_Icc.image (fline_continuous (n := n) (k := k) (lam := lam) (t := t))).sSup_mem
    ((Set.nonempty_Icc.2 zero_le_one).image _)
  exact ⟨q, hq, by unfold JJ fline; rw [← he]⟩

theorem JJ_le {c : ℝ} (h : ∀ q ∈ Set.Icc (0 : ℝ) 1, fline n k lam t q ≤ c) : JJ n k lam t ≤ c := by
  obtain ⟨q, hq, he⟩ := JJ_attained (n := n) (k := k) (lam := lam) (t := t)
  rw [he]; exact h q hq

/-- For `t<1` the maximand is `(1-t)` times the no-reserve maximand with weight `λ-t/(1-t)`. -/
theorem fline_eq_B (ht : t < 1) :
    (1 - t) * B n k lam q - t * A n k q = (1 - t) * B n k (lam - t / (1 - t)) q := by
  have : 1 - t ≠ 0 := (sub_pos.2 ht).ne'
  unfold B; field_simp; ring

/-- The maximizer `q` of `φ(t,·)` is unique: it is zero when `t≥λ/(1+λ)` and otherwise solves
`h(q)=λ-t/(1-t)`. In particular it is less than one. -/
theorem JJ_maximizer (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ht : t ∈ Set.Ioc 0 1) :
    (lam / (1 + lam) ≤ t → ∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ 0 → fline n k lam t q < fline n k lam t 0) ∧
    (t < lam / (1 + lam) → ∃ q₀ ∈ Set.Ioo (0 : ℝ) 1, h n k q₀ = lam - t / (1 - t) ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ q₀ → fline n k lam t q < fline n k lam t q₀) := by
  have hl : (0 : ℝ) < 1 + lam := by linarith
  have hn1 : 1 ≤ n := by omega
  constructor
  · intro h1 q hq hq0
    have hq' : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hq0)
    have hA := A_pos hk hn1 hq' hq.2
    unfold fline; rw [A_zero, B_zero]
    rcases eq_or_lt_of_le ht.2 with h2 | h2
    · rw [h2]; linarith
    · rw [fline_eq_B h2, ← mul_zero (1 - t), ← mul_zero t]
      have hmu : lam - t / (1 - t) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (sub_pos.2 h2)]
        rw [div_le_iff₀ hl] at h1; linarith
      have : B n k (lam - t / (1 - t)) q < 0 := by
        unfold B
        rcases eq_or_lt_of_le hq.2 with h3 | h3
        · rw [h3, A_one hkn.le, C_one hkn]
          have : (0 : ℝ) < k := by exact_mod_cast hk
          nlinarith
        · have := C_pos hk hkn hq' h3; nlinarith
      nlinarith [sub_pos.2 h2]
  · intro h1
    have ht1 : t < 1 := h1.trans ((div_lt_one hl).2 (by linarith))
    have hmu : 0 < lam - t / (1 - t) := by
      rw [sub_pos, div_lt_iff₀ (sub_pos.2 ht1)]
      rw [lt_div_iff₀ hl] at h1; linarith
    have hs := pZero_spec hk hkn hmu
    refine ⟨_, hs.1, hs.2, fun q hq hne => ?_⟩
    unfold fline
    rw [fline_eq_B ht1, fline_eq_B ht1]
    have := B_lt hk hkn hmu hq hne
    nlinarith [sub_pos.2 ht1]

section consts
variable (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam)
include hk hkn hlam

theorem h_qf_lt : h n k (qf n k lam) ∈ Set.Ioo 0 lam := by
  have hp := pZero_spec hk hkn hlam
  have hq := qf_spec hk hkn hlam
  refine ⟨h_pos hk hkn hq.1.1 (hq.1.2.trans hp.1.2), ?_⟩
  have := h_strictMonoOn hk hkn ⟨hq.1.1.le, hq.1.2.trans hp.1.2⟩ ⟨hp.1.1.le, hp.1.2⟩ hq.1.2
  rwa [hp.2] at this

theorem tf_mem : tf n k lam ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 := h_qf_lt hk hkn hlam
  have h2 : 0 < 1 + lam - h n k (qf n k lam) := by linarith [h1.2]
  exact ⟨div_pos (by linarith [h1.2]) h2, (div_lt_one h2).2 (by linarith)⟩

/-- The line indexed by `q_f` is horizontal, at height `V_f=B(q_f)`. -/
theorem fline_qf (t : ℝ) : fline n k lam t (qf n k lam) = Vf n k lam := by
  have hp := pZero_spec hk hkn hlam
  have hq := qf_spec hk hkn hlam
  have hL := L_pos (n := n) hk hq.1.1.le (hq.1.2.trans hp.1.2)
  have h1 := hq.2
  unfold zeta at h1; rw [div_eq_iff hL.ne'] at h1
  have h2 := n_mul_L hkn.le (by omega) (qf n k lam) (n := n) (k := k)
  have h3 := A_sub_C (n := n) (k := k) (qf n k lam)
  unfold fline Vf B
  linear_combination (1 - t) * h3 + (1 - t) * n * h1 + (1 - t) * lam * h2

theorem Vf_eq_B : Vf n k lam = B n k lam (qf n k lam) := by
  have := fline_qf hk hkn hlam 0
  unfold fline at this; linarith

theorem JJ_ge (t : ℝ) : Vf n k lam ≤ JJ n k lam t := by
  have hp := pZero_spec hk hkn hlam
  have hq := qf_spec hk hkn hlam
  rw [← fline_qf hk hkn hlam t]
  exact fline_le_JJ ⟨hq.1.1.le, (hq.1.2.trans hp.1.2).le⟩

theorem JJ_tf : JJ n k lam (tf n k lam) = Vf n k lam := by
  have hq := qf_spec hk hkn hlam
  have hh := h_qf_lt hk hkn hlam
  have ht := tf_mem hk hkn hlam
  have h2 : 1 + lam - h n k (qf n k lam) ≠ 0 := by linarith [hh.2]
  have e : lam - tf n k lam / (1 - tf n k lam) = h n k (qf n k lam) := by
    have : 1 - tf n k lam = 1 / (1 + lam - h n k (qf n k lam)) := by unfold tf; field_simp; ring
    rw [this]; unfold tf; field_simp; ring
  refine le_antisymm (JJ_le fun q hq' => ?_) (JJ_ge hk hkn hlam _)
  rw [← fline_qf hk hkn hlam (tf n k lam)]
  unfold fline
  rw [fline_eq_B ht.2, fline_eq_B ht.2, e]
  have hp0 : pZero n k (h n k (qf n k lam)) = qf n k lam := by
    have h1 := pZero_spec hk hkn hh.1
    have hp := pZero_spec hk hkn hlam
    exact (h_strictMonoOn hk hkn).injOn ⟨h1.1.1.le, h1.1.2⟩ ⟨hq.1.1.le, hq.1.2.trans hp.1.2⟩ h1.2
  have := B_le hk hkn hh.1 hq'
  rw [hp0] at this
  nlinarith [sub_pos.2 ht.2]

/-- Every other price has a strictly larger bound. -/
theorem JJ_gt (hne : t ≠ tf n k lam) : Vf n k lam < JJ n k lam t := by
  refine lt_of_le_of_ne (JJ_ge hk hkn hlam t) fun he => hne ?_
  have hp := pZero_spec hk hkn hlam
  have hq := qf_spec hk hkn hlam
  have hq1 := hq.1.2.trans hp.1.2
  have hh := h_qf_lt hk hkn hlam
  -- `q_f` is an interior maximizer, so the derivative vanishes
  have hd : HasDerivAt (fline n k lam t) (((1 - t) * (lam * (n * D n k (qf n k lam)) -
      n * (k * binP (n - 1) k (qf n k lam))) - t * (n * D n k (qf n k lam)))) (qf n k lam) :=
    ((((hasDerivAt_A _).const_mul lam).sub (hasDerivAt_C _)).const_mul (1 - t) |>.sub
      ((hasDerivAt_A _).const_mul t)).const_add _
  have hmax : IsLocalMax (fline n k lam t) (qf n k lam) := by
    filter_upwards [Ioo_mem_nhds hq.1.1 hq1] with z hz
    rw [fline_qf hk hkn hlam, he]; exact fline_le_JJ ⟨hz.1.le, hz.2.le⟩
  have h0 := hmax.hasDerivAt_eq_zero hd
  rw [← h_mul_D hk hq.1.1.le hq1] at h0
  have hD := D_pos (n := n) hk hq.1.1.le hq1
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n * D n k (qf n k lam)) * ((1 - t) * (lam - h n k (qf n k lam)) - t) = 0 := by
    linear_combination h0
  have h2 := (mul_eq_zero.1 h1).resolve_left (mul_pos hn hD).ne'
  unfold tf
  rw [eq_div_iff (by linarith [hh.2] : 1 + lam - h n k (qf n k lam) ≠ 0)]
  linear_combination -h2

theorem Va_eq_line : Va n k lam a =
    B n k lam (pZero n k lam) - a * (B n k lam (pZero n k lam) + k * (1 - lam)) := by unfold Va; ring

/-- `B(π₀)>B(1)=k(λ-1)`, so `V_a` decreases strictly. -/
theorem slope_pos : 0 < B n k lam (pZero n k lam) + k * (1 - lam) := by
  have h1 := B_lt hk hkn hlam (q := 1) ⟨zero_le_one, le_rfl⟩ (pZero_spec hk hkn hlam).1.2.ne'
  rw [B_one hkn] at h1; linarith

theorem Va_strictAnti : StrictAnti (Va n k lam) := fun x y hxy => by
  rw [Va_eq_line hk hkn hlam, Va_eq_line hk hkn hlam]
  have := slope_pos hk hkn hlam; nlinarith

theorem Va_df : Va n k lam (aF n k lam) = Vf n k lam := by
  rw [Va_eq_line hk hkn hlam]; unfold aF
  rw [div_mul_cancel₀ _ (slope_pos hk hkn hlam).ne']; ring

theorem Vf_le_Va_iff : Vf n k lam ≤ Va n k lam a ↔ a ≤ aF n k lam := by
  rw [← Va_df hk hkn hlam]; exact (Va_strictAnti hk hkn hlam).le_iff_ge

theorem Va_le_Vf_iff : Va n k lam a ≤ Vf n k lam ↔ aF n k lam ≤ a := by
  rw [← Va_df hk hkn hlam]; exact (Va_strictAnti hk hkn hlam).le_iff_ge

theorem aF_pos : 0 < aF n k lam := by
  have hq := qf_spec hk hkn hlam
  have hp := pZero_spec hk hkn hlam
  refine div_pos ?_ (slope_pos hk hkn hlam)
  rw [Vf_eq_B hk hkn hlam]
  linarith [B_lt hk hkn hlam (q := qf n k lam) ⟨hq.1.1.le, (hq.1.2.trans hp.1.2).le⟩ hq.1.2.ne]

theorem aF_lt_tf : aF n k lam < tf n k lam := by
  have hp := pZero_spec hk hkn hlam
  have ht := tf_mem hk hkn hlam
  rw [← (Va_strictAnti hk hkn hlam).lt_iff_gt, Va_df hk hkn hlam, ← JJ_tf hk hkn hlam]
  refine lt_of_lt_of_le ?_ (fline_le_JJ ⟨hp.1.1.le, hp.1.2.le⟩)
  unfold fline Va
  have := A_lt hk hkn.le hp.1.1.le hp.1.2
  nlinarith [ht.1]

end consts

end RMUA
