import RobustMultiUnitAuctions.Control

/-!
# The threshold distribution `G` (Section 4.3)

`ThrHyp n k lam a x c` collects what the construction needs: the sign conditions (A-7). They
cover the three regimes of Theorem 1 and, with `c<0` allowed, the mandatory-sale corollary.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a x c lam : ℝ}

/-- The Vickrey branch of (11). -/
noncomputable def GV (n k : ℕ) (lam x c t : ℝ) : ℝ := lam * HV n k (qs x c t)

/-- The pooling branch of (11). -/
noncomputable def GP (n k : ℕ) (lam x c t : ℝ) : ℝ :=
  lam * HP n k (qs x c t) - Delta n k lam x / J n k (qs x c t)

/-- The threshold CDF (A-5). -/
noncomputable def Gthr (n k : ℕ) (lam x c t : ℝ) : ℝ := max (GV n k lam x c t) (GP n k lam x c t)

/-- Conditions under which the construction works. -/
structure ThrHyp (n k : ℕ) (lam a x c : ℝ) : Prop where
  hk : 1 ≤ k
  hkn : k < n
  hlam : 0 < lam
  hx : 0 < x
  hx1 : x < 1
  hc : c < 1
  ha : a ≤ erU x c
  hT : 0 ≤ Theta n k lam x
  hD : 0 ≤ Delta n k lam x
  /-- a reserve is used only where `c=0` -/
  cD : c ≠ 0 → Delta n k lam x = 0
  /-- pooling is used only where `u=a` -/
  uT : a ≠ erU x c → Theta n k lam x = 0

namespace ThrHyp
variable (H : ThrHyp n k lam a x c)
include H

theorem qmem {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : qs x c t ∈ Set.Ioo (0 : ℝ) 1 :=
  have h := qs_mem H.hx H.hc ht
  ⟨H.hx.trans h.1, h.2⟩

theorem u_lt_one : erU x c < 1 := by
  unfold erU; nlinarith [mul_pos (sub_pos.2 H.hc) (sub_pos.2 H.hx1)]

theorem tc_pos {t : ℝ} (ht : erU x c ≤ t) : 0 < t - c :=
  sub_pos.2 ((c_lt_erU H.hx H.hc).trans_le ht)

theorem GP_sub_GV {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    J n k (qs x c t) * (GP n k lam x c t - GV n k lam x c t) =
      lam * Gam n k (qs x c t) - Delta n k lam x := by
  have hJ := J_pos H.hk H.hkn (H.qmem ht).1.le (H.qmem ht).2
  unfold GP GV Gam; field_simp; ring

theorem lam_Gam_x : lam * Gam n k x - Delta n k lam x = J n k x * Theta n k lam x / D n k x := by
  have hD := D_pos (n := n) H.hk H.hx.le H.hx1
  rw [Gam_eq H.hk H.hkn H.hx.le H.hx1, Delta, Theta, HV]; field_simp; ring

/-- The comparison function of the two branches increases strictly in `t`. -/
theorem cmp_strictMonoOn :
    StrictMonoOn (fun t => lam * Gam n k (qs x c t) - Delta n k lam x) (Set.Ioo (erU x c) 1) := by
  intro s hs t ht hst
  have h1 := qs_strictAntiOn H.hx H.hc (Set.mem_Ici.2 hs.1.le) (Set.mem_Ici.2 ht.1.le) hst
  have h2 := Gam_strictAntiOn H.hk H.hkn (H.qmem ht) (H.qmem hs) h1
  beta_reduce
  linarith [mul_lt_mul_of_pos_left h2 H.hlam]

theorem GV_lt_GP_iff {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    GV n k lam x c t < GP n k lam x c t ↔ Delta n k lam x < lam * Gam n k (qs x c t) := by
  have hJ := J_pos H.hk H.hkn (H.qmem ht).1.le (H.qmem ht).2
  have h := H.GP_sub_GV ht
  constructor
  · intro h1; nlinarith [mul_pos hJ (sub_pos.2 h1)]
  · intro h1
    have : 0 < J n k (qs x c t) * (GP n k lam x c t - GV n k lam x c t) := by rw [h]; linarith
    linarith [(pos_iff_pos_of_mul_pos this).1 hJ]

theorem GP_lt_GV_iff {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    GP n k lam x c t < GV n k lam x c t ↔ lam * Gam n k (qs x c t) < Delta n k lam x := by
  have hJ := J_pos H.hk H.hkn (H.qmem ht).1.le (H.qmem ht).2
  have h := H.GP_sub_GV ht
  constructor
  · intro h1; nlinarith [mul_pos hJ (sub_pos.2 h1)]
  · intro h1
    by_contra h2
    push Not at h2
    nlinarith [mul_nonneg hJ.le (sub_nonneg.2 h2)]

/-- With `c≠0` pooling is strictly preferred at every threshold. -/
theorem pool_of_c {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) (hc0 : c ≠ 0) :
    GV n k lam x c t < GP n k lam x c t := by
  rw [H.GV_lt_GP_iff ht, H.cD hc0]
  exact mul_pos H.hlam (Gam_pos H.hk H.hkn (H.qmem ht).1 (H.qmem ht).2)

/-- With `u≠a` the reserve is strictly preferred at every threshold. -/
theorem vick_of_u {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) (hu : a ≠ erU x c) :
    GP n k lam x c t < GV n k lam x c t := by
  rw [H.GP_lt_GV_iff ht]
  have h1 := H.lam_Gam_x
  rw [H.uT hu, mul_zero, zero_div] at h1
  have h2 := Gam_strictAntiOn H.hk H.hkn ⟨H.hx, H.hx1⟩ (H.qmem ht) (qs_mem H.hx H.hc ht).1
  linarith [mul_lt_mul_of_pos_left h2 H.hlam]

/-- The two branches cross at most once. -/
theorem countable_ties : {t ∈ Set.Ioo (erU x c) 1 | GV n k lam x c t = GP n k lam x c t}.Countable := by
  refine Set.Subsingleton.countable fun s hs t ht => ?_
  refine H.cmp_strictMonoOn.injOn hs.1 ht.1 ?_
  have h1 := H.GP_sub_GV hs.1
  have h2 := H.GP_sub_GV ht.1
  rw [hs.2, sub_self, mul_zero] at h1
  rw [ht.2, sub_self, mul_zero] at h2
  rw [← h1, ← h2]

/-! ### Bounds and differential equations -/

theorem GV_pos {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : 0 < GV n k lam x c t :=
  mul_pos H.hlam (HV_pos H.hk (H.qmem ht).1 (H.qmem ht).2)

theorem GP_le {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    GP n k lam x c t ≤ lam * HP n k (qs x c t) := by
  have := div_nonneg H.hD (J_pos H.hk H.hkn (H.qmem ht).1.le (H.qmem ht).2).le
  unfold GP; linarith

theorem Gthr_pos {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : 0 < Gthr n k lam x c t :=
  (H.GV_pos ht).trans_le (le_max_left _ _)

theorem Gthr_le {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    Gthr n k lam x c t ≤ lam * HP n k (qs x c t) :=
  max_le (mul_le_mul_of_nonneg_left (HV_lt_HP H.hk H.hkn (H.qmem ht).1 (H.qmem ht).2).le H.hlam.le)
    (H.GP_le ht)

/-- `h(q)G(t) < λ` on the whole support. -/
theorem h_mul_Gthr_lt {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    h n k (qs x c t) * Gthr n k lam x c t < lam := by
  have h0 := h_pos H.hk H.hkn (H.qmem ht).1 (H.qmem ht).2
  have h1 := HP_lt_inv_h H.hk H.hkn (H.qmem ht).1 (H.qmem ht).2
  rw [lt_div_iff₀ h0] at h1
  nlinarith [mul_le_mul_of_nonneg_left (H.Gthr_le ht) h0.le, mul_lt_mul_of_pos_left h1 H.hlam]

/-- First equation in (A-9). -/
theorem hasDerivAt_GV {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    HasDerivAt (GV n k lam x c) ((lam - h n k (qs x c t) * GV n k lam x c t) / (t - c)) t := by
  have hq := H.qmem ht
  have h0 := (H.tc_pos ht.1.le).ne'
  refine (((hasDerivAt_HV H.hk H.hkn hq.1 hq.2).comp t
    (hasDerivAt_qs H.hx H.hc ht.1.le)).const_mul lam).congr_deriv ?_
  unfold GV
  have := hq.1.ne'
  field_simp; ring

/-- Second equation in (A-9). -/
theorem hasDerivAt_GP {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    HasDerivAt (GP n k lam x c)
      ((lam - h n k (qs x c t) * GP n k lam x c t) / ((t - c) * gam n k (qs x c t))) t := by
  have hq := H.qmem ht
  have h0 := (H.tc_pos ht.1.le).ne'
  have hJ := (J_pos H.hk H.hkn hq.1.le hq.2).ne'
  have hDq := (D_pos (n := n) H.hk hq.1.le hq.2).ne'
  have h1q := (sub_pos.2 hq.2).ne'
  have hq0 := hq.1.ne'
  have hg := (gam_pos H.hk H.hkn hq.1.le hq.2).ne'
  have hqs := hasDerivAt_qs H.hx H.hc ht.1.le
  refine ((((hasDerivAt_HP H.hk H.hkn hq.1 hq.2).comp t hqs).const_mul lam).sub
    ((hasDerivAt_const t (Delta n k lam x)).div ((hasDerivAt_J H.hk _).comp t hqs) hJ)).congr_deriv ?_
  unfold GP
  simp only [Function.comp]
  rw [dD_eq H.hk H.hkn hq.1 hq.2]
  have eg : gam n k (qs x c t) * ((1 - qs x c t) * D n k (qs x c t)) = J n k (qs x c t) := by
    unfold gam; field_simp
  have e2 : (1 - qs x c t) * D n k (qs x c t) / J n k (qs x c t) = 1 / gam n k (qs x c t) := by
    rw [← eg]; field_simp
  have e3 : (0 * J n k (qs x c t) - Delta n k lam x * (-((1 - qs x c t) *
      (h n k (qs x c t) * D n k (qs x c t) / qs x c t)) * (-qs x c t / (t - c)))) /
      J n k (qs x c t) ^ 2 = - (Delta n k lam x * h n k (qs x c t) / (t - c) / J n k (qs x c t)) *
        ((1 - qs x c t) * D n k (qs x c t) / J n k (qs x c t)) := by
    field_simp; ring
  rw [e3, e2]
  field_simp; ring

/-! ### Continuity up to the endpoints -/

theorem Gthr_u : Gthr n k lam x c (erU x c) = 0 := by
  unfold Gthr GV GP
  rw [qs_u H.hx H.hc]
  simp [HV, HP, I_one, L_one, J_one]

theorem Gthr_one : Gthr n k lam x c 1 = 1 := by
  have hD := D_pos (n := n) H.hk H.hx.le H.hx1
  have hJ := J_pos H.hk H.hkn H.hx.le H.hx1
  unfold Gthr GV GP
  rw [qs_one H.hc]
  have h1 : lam * HP n k x - Delta n k lam x / J n k x = 1 := by
    unfold HP Delta; field_simp; ring
  rw [h1, max_eq_right]
  have := H.hT
  rw [HV, ← mul_div_assoc, div_le_one hD]
  unfold Theta at this; linarith

theorem continuousOn_Gthr : ContinuousOn (Gthr n k lam x c) (Set.Icc (erU x c) 1) := by
  have hint : ∀ t ∈ Set.Ioc (erU x c) 1, ContinuousWithinAt (Gthr n k lam x c) (Set.Icc (erU x c) 1) t := by
    intro t ht
    have hq0 := qs_pos H.hx H.hc ht.1.le
    have hq1 : qs x c t < 1 := by
      have := qs_strictAntiOn H.hx H.hc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.1.le) ht.1
      rwa [qs_u H.hx H.hc] at this
    have hqs := (hasDerivAt_qs H.hx H.hc ht.1.le).continuousAt
    have h1 : ContinuousAt (GV n k lam x c) t :=
      (ContinuousAt.comp (f := qs x c) (g := HV n k)
        (hasDerivAt_HV H.hk H.hkn hq0 hq1).continuousAt hqs).const_mul lam
    have h2 : ContinuousAt (GP n k lam x c) t :=
      ((ContinuousAt.comp (f := qs x c) (g := HP n k)
        (hasDerivAt_HP H.hk H.hkn hq0 hq1).continuousAt hqs).const_mul lam).sub
      (continuousAt_const.div (ContinuousAt.comp (f := qs x c) (g := J n k)
        (continuous_J H.hk).continuousAt hqs) (J_pos H.hk H.hkn hq0.le hq1).ne')
    have h3 : ContinuousAt (Gthr n k lam x c) t := Tendsto.max h1 h2
    exact h3.continuousWithinAt
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    rw [ContinuousWithinAt, H.Gthr_u]
    have h3 : Tendsto (qs x c) (𝓝[>] (erU x c)) (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := (hasDerivAt_qs H.hx H.hc (t := erU x c) le_rfl).continuousAt.tendsto
        rw [qs_u H.hx H.hc] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT H.u_lt_one] with t ht using (H.qmem ht).2
    have h4 : Tendsto (fun t => lam * HP n k (qs x c t)) (𝓝[>] (erU x c)) (𝓝 0) := by
      simpa using ((tendsto_HP_one H.hk H.hkn).comp h3).const_mul lam
    have h5 : Tendsto (Gthr n k lam x c) (𝓝[>] (erU x c)) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT H.u_lt_one] with t ht using (H.Gthr_pos ht).le
      · filter_upwards [Ioo_mem_nhdsGT H.u_lt_one] with t ht using H.Gthr_le ht
    have h6 : Set.Icc (erU x c) 1 ⊆ insert (erU x c) (Set.Ioi (erU x c)) := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h6)
    rw [nhdsWithin_insert, tendsto_sup]
    refine ⟨?_, h5⟩
    rw [← H.Gthr_u]; exact tendsto_pure_nhds _ _
  · exact hint t ⟨h, ht.2⟩

end ThrHyp

/-! ### Densities for a format rule `S` -/

/-- A measurable rule: thresholds in `S` use Vickrey, the others pool. It must follow the larger term
in (A-5); ties are free. -/
structure FormatRule (n k : ℕ) (lam x c : ℝ) (S : Set ℝ) : Prop where
  meas : MeasurableSet S
  vick : ∀ t ∈ Set.Ioo (erU x c) 1, GP n k lam x c t < GV n k lam x c t → t ∈ S
  pool : ∀ t ∈ Set.Ioo (erU x c) 1, GV n k lam x c t < GP n k lam x c t → t ∉ S

open Classical in
/-- Unconditional density of the threshold together with the Vickrey format. -/
noncomputable def dV (n k : ℕ) (lam x c : ℝ) (S : Set ℝ) (t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (erU x c) 1 ∩ S then (lam - h n k (qs x c t) * GV n k lam x c t) / (t - c) else 0

open Classical in
/-- Unconditional density of the threshold together with the pooling format. -/
noncomputable def dP (n k : ℕ) (lam x c : ℝ) (S : Set ℝ) (t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (erU x c) 1 ∩ Sᶜ then
    (lam - h n k (qs x c t) * GP n k lam x c t) / ((t - c) * gam n k (qs x c t)) else 0

namespace ThrHyp
variable (H : ThrHyp n k lam a x c) {S : Set ℝ}
include H

omit H in
theorem gv_of_mem (hS : FormatRule n k lam x c S) {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) (h : t ∈ S) :
    GP n k lam x c t ≤ GV n k lam x c t := by
  by_contra h1; exact hS.pool t ht (not_le.1 h1) h

omit H in
theorem gp_of_notMem (hS : FormatRule n k lam x c S) {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1)
    (h : t ∉ S) : GV n k lam x c t ≤ GP n k lam x c t := by
  by_contra h1; exact h (hS.vick t ht (not_le.1 h1))

theorem dV_nonneg (t : ℝ) : 0 ≤ dV n k lam x c S t := by
  unfold dV; split_ifs with h
  · have h0 := h_pos H.hk H.hkn (H.qmem h.1).1 (H.qmem h.1).2
    refine div_nonneg ?_ (H.tc_pos h.1.1.le).le
    have := mul_le_mul_of_nonneg_left (le_max_left (GV n k lam x c t) (GP n k lam x c t)) h0.le
    have h2 := H.h_mul_Gthr_lt h.1
    unfold Gthr at h2; linarith
  · exact le_rfl

theorem dP_nonneg (t : ℝ) : 0 ≤ dP n k lam x c S t := by
  unfold dP; split_ifs with h
  · have h0 := h_pos H.hk H.hkn (H.qmem h.1).1 (H.qmem h.1).2
    refine div_nonneg ?_ (mul_nonneg (H.tc_pos h.1.1.le).le
      (gam_pos H.hk H.hkn (H.qmem h.1).1.le (H.qmem h.1).2).le)
    have := mul_le_mul_of_nonneg_left (le_max_right (GV n k lam x c t) (GP n k lam x c t)) h0.le
    have h2 := H.h_mul_Gthr_lt h.1
    unfold Gthr at h2; linarith
  · exact le_rfl

omit H in
theorem measurable_piece {f : ℝ → ℝ} {T : Set ℝ} [DecidablePred (· ∈ T)] (hT : MeasurableSet T)
    (hf : ContinuousOn f T) : Measurable fun t => if t ∈ T then f t else 0 := by
  have := ContinuousOn.measurable_piecewise (f := f) (g := fun _ => (0 : ℝ)) hf continuousOn_const hT
  exact this

theorem continuousOn_h_qs : ContinuousOn (fun t => h n k (qs x c t)) (Set.Ioo (erU x c) 1) :=
  (continuousOn_h H.hk).comp ((continuousOn_qs H.hx H.hc).mono fun _ ht => ht.1.le)
    fun t ht => ⟨(H.qmem ht).1.le, (H.qmem ht).2⟩

theorem measurable_dV (hS : MeasurableSet S) : Measurable (dV n k lam x c S) := by
  classical
  refine measurable_piece (measurableSet_Ioo.inter hS) (ContinuousOn.mono ?_ Set.inter_subset_left)
  exact (continuousOn_const.sub (H.continuousOn_h_qs.mul fun t ht =>
    (H.hasDerivAt_GV ht).continuousAt.continuousWithinAt)).div (by fun_prop)
    fun t ht => (H.tc_pos ht.1.le).ne'

theorem continuousOn_gam_qs : ContinuousOn (fun t => gam n k (qs x c t)) (Set.Ioo (erU x c) 1) := by
  have hq : ContinuousOn (qs x c) (Set.Ioo (erU x c) 1) :=
    (continuousOn_qs H.hx H.hc).mono fun _ ht => ht.1.le
  exact ((continuous_J H.hk).comp_continuousOn hq).div ((continuousOn_const.sub hq).mul
    (continuous_D.comp_continuousOn hq)) fun t ht => (mul_pos (sub_pos.2 (H.qmem ht).2)
      (D_pos H.hk (H.qmem ht).1.le (H.qmem ht).2)).ne'

theorem measurable_dP (hS : MeasurableSet S) : Measurable (dP n k lam x c S) := by
  classical
  refine measurable_piece (measurableSet_Ioo.inter hS.compl)
    (ContinuousOn.mono ?_ Set.inter_subset_left)
  refine (continuousOn_const.sub (H.continuousOn_h_qs.mul fun t ht =>
    (H.hasDerivAt_GP ht).continuousAt.continuousWithinAt)).div
    ((by fun_prop : ContinuousOn (fun t => t - c) _).mul H.continuousOn_gam_qs)
    fun t ht => (mul_pos (H.tc_pos ht.1.le) (gam_pos H.hk H.hkn (H.qmem ht).1.le (H.qmem ht).2)).ne'

/-- The derivative bound `λ n/[(u-c)(n-k)]` on both densities. -/
theorem dens_bound (hS : FormatRule n k lam x c S) (t : ℝ) :
    dV n k lam x c S t + dP n k lam x c S t ≤ lam * n / ((erU x c - c) * (n - k)) := by
  have hnk : (0 : ℝ) < n - k := by have : (k : ℝ) < n := by exact_mod_cast H.hkn
                                   linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := H.hkn; omega : 0 < n)
  have hu0 : 0 < erU x c - c := H.tc_pos le_rfl
  have hB : 0 ≤ lam * n / ((erU x c - c) * (n - k)) :=
    div_nonneg (mul_nonneg H.hlam.le hn.le) (mul_pos hu0 hnk).le
  by_cases ht : t ∈ Set.Ioo (erU x c) 1
  swap
  · unfold dV dP
    rw [if_neg (fun h => ht h.1), if_neg (fun h => ht h.1)]; simpa using hB
  have h0 := h_pos H.hk H.hkn (H.qmem ht).1 (H.qmem ht).2
  have htc := H.tc_pos ht.1.le
  have hg := gam_ge H.hk H.hkn.le (H.qmem ht).1.le (H.qmem ht).2
  have hgp := gam_pos H.hk H.hkn (H.qmem ht).1.le (H.qmem ht).2
  have hkey : ∀ y, 0 ≤ y → ∀ g, ((n : ℝ) - k) / n ≤ g →
      (lam - h n k (qs x c t) * y) / ((t - c) * g) ≤ lam * n / ((erU x c - c) * (n - k)) := by
    intro y hy g hg'
    have hg0 : 0 < g := (div_pos hnk hn).trans_le hg'
    rw [div_le_iff₀ hn] at hg'
    rw [div_le_div_iff₀ (mul_pos htc hg0) (mul_pos hu0 hnk)]
    have e1 : lam - h n k (qs x c t) * y ≤ lam := by linarith [mul_nonneg h0.le hy]
    have e2 : (erU x c - c) * (n - k) ≤ (t - c) * (g * n) :=
      mul_le_mul (by linarith [ht.1]) hg' hnk.le htc.le
    calc _ ≤ lam * ((erU x c - c) * (n - k)) := mul_le_mul_of_nonneg_right e1 (mul_pos hu0 hnk).le
      _ ≤ lam * ((t - c) * (g * n)) := mul_le_mul_of_nonneg_left e2 H.hlam.le
      _ = _ := by ring
  have hG := (H.GV_pos ht).le
  unfold dV dP
  by_cases hs : t ∈ S
  · rw [if_pos ⟨ht, hs⟩, if_neg (fun h => h.2 hs), add_zero]
    have := hkey _ hG 1 (by rw [div_le_one hn]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                            linarith)
    rwa [mul_one] at this
  · rw [if_neg (fun h => hs h.2), if_pos ⟨ht, hs⟩, zero_add]
    exact hkey _ (hG.trans (gp_of_notMem hS ht hs)) _ hg

theorem integrableOn_dV (hS : FormatRule n k lam x c S) (p q : ℝ) :
    IntegrableOn (dV n k lam x c S) (Set.Ioo p q) :=
  Integrable.of_bound (C := lam * n / ((erU x c - c) * (n - k)))
    (H.measurable_dV hS.meas).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (H.dV_nonneg t)]
      linarith [H.dens_bound hS t, H.dP_nonneg (S := S) t])

theorem integrableOn_dP (hS : FormatRule n k lam x c S) (p q : ℝ) :
    IntegrableOn (dP n k lam x c S) (Set.Ioo p q) :=
  Integrable.of_bound (C := lam * n / ((erU x c - c) * (n - k)))
    (H.measurable_dP hS.meas).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (H.dP_nonneg t)]
      linarith [H.dens_bound hS t, H.dV_nonneg (S := S) t])

theorem ii_dens (hS : FormatRule n k lam x c S) {p q : ℝ} (hpq : p ≤ q) :
    IntervalIntegrable (fun t => dV n k lam x c S t + dP n k lam x c S t) volume p q := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpq]
  exact (H.integrableOn_dV hS p q).add (H.integrableOn_dP hS p q)

theorem hasDerivAt_Gthr (hS : FormatRule n k lam x c S) {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1)
    (hne : GV n k lam x c t ≠ GP n k lam x c t) :
    HasDerivAt (Gthr n k lam x c) (dV n k lam x c S t + dP n k lam x c S t) t := by
  have cV := (H.hasDerivAt_GV ht).continuousAt
  have cP := (H.hasDerivAt_GP ht).continuousAt
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have hs := hS.pool t ht h1
    have e : Gthr n k lam x c =ᶠ[𝓝 t] GP n k lam x c := by
      filter_upwards [cV.eventually_lt cP h1] with z hz using max_eq_right hz.le
    refine ((H.hasDerivAt_GP ht).congr_of_eventuallyEq e).congr_deriv ?_
    unfold dV dP; rw [if_neg (fun h => hs h.2), if_pos ⟨ht, hs⟩, zero_add]
  · have hs := hS.vick t ht h1
    have e : Gthr n k lam x c =ᶠ[𝓝 t] GV n k lam x c := by
      filter_upwards [cP.eventually_lt cV h1] with z hz using max_eq_left hz.le
    refine ((H.hasDerivAt_GV ht).congr_of_eventuallyEq e).congr_deriv ?_
    unfold dV dP; rw [if_pos ⟨ht, hs⟩, if_neg (fun h => h.2 hs), add_zero]

/-- The densities integrate to `G`. -/
theorem integral_dens_eq (hS : FormatRule n k lam x c S) {t : ℝ} (ht : t ∈ Set.Icc (erU x c) 1) :
    ∫ s in (erU x c)..t, (dV n k lam x c S s + dP n k lam x c S s) = Gthr n k lam x c t := by
  have := integral_eq_of_hasDerivAt_off_countable_of_le (Gthr n k lam x c) _ ht.1 H.countable_ties
    (H.continuousOn_Gthr.mono (Set.Icc_subset_Icc_right ht.2)) (fun s hs => ?_) (H.ii_dens hS ht.1)
  · rw [this, H.Gthr_u, sub_zero]
  · have hs1 : s ∈ Set.Ioo (erU x c) 1 := ⟨hs.1.1, hs.1.2.trans_le ht.2⟩
    exact H.hasDerivAt_Gthr hS hs1 fun h => hs.2 ⟨hs1, h⟩

theorem integral_dens_low (hS : FormatRule n k lam x c S) :
    ∫ s in a..(erU x c), (dV n k lam x c S s + dP n k lam x c S s) = 0 := by
  rw [intervalIntegral.integral_of_le H.ha]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : t ∉ Set.Ioo (erU x c) 1 := fun h => not_lt.2 ht.2 h.1
  unfold dV dP; rw [if_neg (fun h => this h.1), if_neg (fun h => this h.1), add_zero]

theorem integral_dens_total (hS : FormatRule n k lam x c S) :
    (0 : ℝ) + ∫ s in a..1, (dV n k lam x c S s + dP n k lam x c S s) = 1 := by
  rw [zero_add, ← intervalIntegral.integral_add_adjacent_intervals (H.ii_dens hS H.ha)
    (H.ii_dens hS H.u_lt_one.le), H.integral_dens_low hS,
    H.integral_dens_eq hS ⟨H.u_lt_one.le, le_rfl⟩, H.Gthr_one, zero_add]

end ThrHyp

/-- The seller's lottery of Section 4.3 for a format rule `S`. -/
noncomputable def thrLottery {n k : ℕ} {lam a x c : ℝ} {S : Set ℝ} (H : ThrHyp n k lam a x c)
    (hS : FormatRule n k lam x c S) : Lottery a 1 :=
  Lottery.ofDensities (H.ha.trans H.u_lt_one.le) 0 (dV n k lam x c S) (dP n k lam x c S) le_rfl
    (H.measurable_dV hS.meas) (H.measurable_dP hS.meas) H.dV_nonneg H.dP_nonneg
    (H.integrableOn_dV hS a 1) (H.integrableOn_dP hS a 1) (H.integral_dens_total hS)

namespace ThrHyp
variable (H : ThrHyp n k lam a x c) {S : Set ℝ} (hS : FormatRule n k lam x c S)

theorem has : (thrLottery H hS).HasDensities 0 (dV n k lam x c S) (dP n k lam x c S) :=
  Lottery.ofDensities_has _ _ _ _ _ _ _ _ _ _ _ _

/-- The combined threshold CDF of the lottery is `G`. -/
theorem cdf_eq_Gthr {t : ℝ} (ht : t ∈ Set.Ico (erU x c) 1) :
    (thrLottery H hS).cdf t = Gthr n k lam x c t := by
  rw [(H.has hS).cdf_eq ⟨H.ha.trans ht.1, ht.2⟩, ← intervalIntegral.integral_add_adjacent_intervals
    (H.ii_dens hS H.ha) (H.ii_dens hS ht.1), H.integral_dens_low hS,
    H.integral_dens_eq hS ⟨ht.1, ht.2.le⟩, zero_add, zero_add]

theorem cdf_low {t : ℝ} (hat : a ≤ t) (ht : t ≤ erU x c) : (thrLottery H hS).cdf t = 0 := by
  have h1 : (thrLottery H hS).cdf t ≤ (thrLottery H hS).cdf (erU x c) :=
    measureReal_mono (Iic_subset_Iic.2 ht)
  rw [H.cdf_eq_Gthr hS ⟨le_rfl, H.u_lt_one⟩, H.Gthr_u] at h1
  exact le_antisymm h1 measureReal_nonneg

include H hS in
/-- The slope (A-8) vanishes at the target tail. -/
theorem slope_zero {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    slope n k lam (t * dV n k lam x c S t) ((t - a) * dP n k lam x c S t) (Gthr n k lam x c t)
      (qs x c t) = 0 := by
  have htc := (H.tc_pos ht.1.le).ne'
  have hq := H.qmem ht
  have hg := (gam_pos H.hk H.hkn hq.1.le hq.2).ne'
  have h1q := (sub_pos.2 hq.2).ne'
  unfold slope dV dP
  by_cases hs : t ∈ S
  · rw [if_pos ⟨ht, hs⟩, if_neg (fun h => h.2 hs)]
    have hle := gv_of_mem hS ht hs
    have hc0 : c = 0 := by
      by_contra hc; exact absurd (H.pool_of_c ht hc) (not_lt.2 hle)
    have e : t * ((lam - h n k (qs x c t) * GV n k lam x c t) / (t - c)) =
        lam - h n k (qs x c t) * GV n k lam x c t := by
      have h2 : t = t - c := by rw [hc0, sub_zero]
      nth_rewrite 1 [h2]
      exact mul_div_cancel₀ _ htc
    rw [Gthr, max_eq_left hle, e]; ring
  · rw [if_neg (fun h => hs h.2), if_pos ⟨ht, hs⟩]
    have hle := gp_of_notMem hS ht hs
    have hu : a = erU x c := by
      by_contra hu; exact absurd (H.vick_of_u ht hu) (not_lt.2 hle)
    rw [Gthr, max_eq_right hle]
    have h3 : t - a = (t - c) * (1 - qs x c t) := by
      rw [hu]; unfold erU qs; field_simp; ring
    rw [h3]; field_simp; ring

/-- `F⋆` is the unique worst law for the lottery. -/
theorem worst {F : Measure ℝ} (hF : IsLaw a 1 F) :
    lotLoss n k a 1 lam (thrLottery H hS) F ≤ lotLoss n k a 1 lam (thrLottery H hS) (erLaw x c) ∧
      (lotLoss n k a 1 lam (thrLottery H hS) F = lotLoss n k a 1 lam (thrLottery H hS) (erLaw x c) →
        F = erLaw x c) := by
  refine (H.has hS).worst_of_control H.hk H.hkn H.hlam H.hx H.hx1.le H.hc H.ha (fun t ht => ?_) ?_ hF
  · have : t ∉ Set.Ioo (erU x c) 1 := fun h => not_lt.2 ht.2.le h.1
    refine ⟨?_, ?_, H.cdf_low hS ht.1.le ht.2.le⟩
    · unfold dV; rw [if_neg (fun h => this h.1)]
    · unfold dP; rw [if_neg (fun h => this h.1)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [H.cdf_eq_Gthr hS ⟨ht.1.le, ht.2⟩]
    exact ⟨H.Gthr_pos ht, H.slope_zero hS ht⟩

/-- Where the Vickrey thresholds are. -/
theorem ae_KV : ∀ᵐ s ∂(thrLottery H hS).KV, s ∈ Set.Ioo (erU x c) 1 ∩ S := by
  have hm : MeasurableSet (Set.Ioo (erU x c) 1 ∩ S)ᶜ := (measurableSet_Ioo.inter hS.meas).compl
  rw [ae_iff, (H.has hS).eqV]
  change (_ : Measure ℝ) (Set.Ioo (erU x c) 1 ∩ S)ᶜ = 0
  rw [Measure.add_apply, withDensity_apply _ hm]
  simp only [ENNReal.ofReal_zero, zero_smul, Measure.coe_zero, Pi.zero_apply, zero_add]
  refine (setLIntegral_congr_fun hm fun t ht => ?_).trans (lintegral_zero)
  unfold dV; rw [if_neg ht]; simp

/-- Where the pooling thresholds are. -/
theorem ae_KP : ∀ᵐ s ∂(thrLottery H hS).KP, s ∈ Set.Ioo (erU x c) 1 ∩ Sᶜ := by
  have hm : MeasurableSet (Set.Ioo (erU x c) 1 ∩ Sᶜ)ᶜ := (measurableSet_Ioo.inter hS.meas.compl).compl
  rw [ae_iff, (H.has hS).eqP]
  change (_ : Measure ℝ) (Set.Ioo (erU x c) 1 ∩ Sᶜ)ᶜ = 0
  rw [withDensity_apply _ hm]
  refine (setLIntegral_congr_fun hm fun t ht => ?_).trans (lintegral_zero)
  unfold dP; rw [if_neg ht]; simp

/-- The loss at `F⋆` equals `Ψ`. -/
theorem lotLoss_star : lotLoss n k a 1 lam (thrLottery H hS) (erLaw x c) = psi n k lam x c := by
  refine lotLoss_erLaw H.hx H.hx1.le H.hc H.hkn.le H.ha _ ?_ ?_
  · filter_upwards [H.ae_KV hS] with s hs
    have hc0 : c = 0 := by
      by_contra hc; exact absurd (H.pool_of_c hs.1 hc) (not_lt.2 (gv_of_mem hS hs.1 hs.2))
    exact ⟨⟨hs.1.1.le, hs.1.2.le⟩, by rw [hc0]; ring⟩
  · filter_upwards [H.ae_KP hS] with s hs
    refine ⟨⟨hs.1.1.le, hs.1.2.le⟩, ?_⟩
    by_contra hu; exact absurd (H.vick_of_u hs.1 hu) (not_lt.2 (gp_of_notMem hS hs.1 hs.2))

end ThrHyp

end RMUA
