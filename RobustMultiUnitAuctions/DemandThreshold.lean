import RobustMultiUnitAuctions.DemandLayer

/-!
# The threshold distribution when buyers want several units (Appendix A.3)

As in Section 4.3, with two changes. The CDF may start with an atom at the floor, and the densities
need not be bounded near the lowest threshold.
-/

namespace RMUA.Dem
open Finset MeasureTheory Set Filter Topology

variable {P : Par} {a x c lam : ℝ}

/-- The Vickrey branch of (11). -/
noncomputable def GV (P : Par) (lam x c t : ℝ) : ℝ := lam * HV P (qs x c t)

/-- The pooling branch of (11). -/
noncomputable def GP (P : Par) (lam x c t : ℝ) : ℝ :=
  lam * HP P (qs x c t) - Delta P lam x / J P (qs x c t)

/-- The probability of the lowest threshold. It is `λ/h(1)` if support information is high,
`⌊k/d⌋+1=n` and `k` is not a multiple of `d`, and zero otherwise. -/
noncomputable def atom (P : Par) (lam x : ℝ) : ℝ := if Delta P lam x = 0 then lam * HP1 P else 0

/-- The threshold CDF (A-5), with its value at the lowest threshold. -/
noncomputable def Gthr (P : Par) (lam x c t : ℝ) : ℝ :=
  if t ≤ erU x c then atom P lam x else max (GV P lam x c t) (GP P lam x c t)

theorem Gthr_eq {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    Gthr P lam x c t = max (GV P lam x c t) (GP P lam x c t) := if_neg (not_le.2 ht.1)

/-- Conditions under which the construction works. -/
structure ThrHyp (P : Par) (lam a x c : ℝ) : Prop where
  hlam : 0 < lam
  hx : 0 < x
  hx1 : x < 1
  hc : c < 1
  ha : a ≤ erU x c
  hT : 0 ≤ Theta P lam x
  hD : 0 ≤ Delta P lam x
  /-- a reserve is used only where `c=0` -/
  cD : c ≠ 0 → Delta P lam x = 0
  /-- pooling is used only where `u=a` -/
  uT : a ≠ erU x c → Theta P lam x = 0

namespace ThrHyp
variable (H : ThrHyp P lam a x c)
include H

theorem qmem {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : qs x c t ∈ Set.Ioo (0 : ℝ) 1 :=
  have h := qs_mem H.hx H.hc ht
  ⟨H.hx.trans h.1, h.2⟩

theorem u_lt_one : erU x c < 1 := by
  unfold erU; nlinarith [mul_pos (sub_pos.2 H.hc) (sub_pos.2 H.hx1)]

theorem tc_pos {t : ℝ} (ht : erU x c ≤ t) : 0 < t - c :=
  sub_pos.2 ((c_lt_erU H.hx H.hc).trans_le ht)

theorem GP_sub_GV {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    J P (qs x c t) * (GP P lam x c t - GV P lam x c t) =
      lam * Gam P (qs x c t) - Delta P lam x := by
  have hJ := J_pos P (H.qmem ht).1.le (H.qmem ht).2
  unfold GP GV Gam; field_simp; ring

theorem lam_Gam_x : lam * Gam P x - Delta P lam x = J P x * Theta P lam x / D P x := by
  have hD := D_pos P H.hx.le H.hx1
  rw [Gam_eq P H.hx.le H.hx1, Delta, Theta, HV]; field_simp; ring

/-- The comparison function of the two branches increases strictly in `t`. -/
theorem cmp_strictMonoOn :
    StrictMonoOn (fun t => lam * Gam P (qs x c t) - Delta P lam x) (Set.Ioo (erU x c) 1) := by
  intro s hs t ht hst
  have h1 := qs_strictAntiOn H.hx H.hc (Set.mem_Ici.2 hs.1.le) (Set.mem_Ici.2 ht.1.le) hst
  have h2 := Gam_strictAntiOn P (H.qmem ht) (H.qmem hs) h1
  beta_reduce
  linarith [mul_lt_mul_of_pos_left h2 H.hlam]

theorem GV_lt_GP_iff {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    GV P lam x c t < GP P lam x c t ↔ Delta P lam x < lam * Gam P (qs x c t) := by
  have hJ := J_pos P (H.qmem ht).1.le (H.qmem ht).2
  have h := H.GP_sub_GV ht
  constructor
  · intro h1; nlinarith [mul_pos hJ (sub_pos.2 h1)]
  · intro h1
    have : 0 < J P (qs x c t) * (GP P lam x c t - GV P lam x c t) := by rw [h]; linarith
    linarith [(pos_iff_pos_of_mul_pos this).1 hJ]

theorem GP_lt_GV_iff {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    GP P lam x c t < GV P lam x c t ↔ lam * Gam P (qs x c t) < Delta P lam x := by
  have hJ := J_pos P (H.qmem ht).1.le (H.qmem ht).2
  have h := H.GP_sub_GV ht
  constructor
  · intro h1; nlinarith [mul_pos hJ (sub_pos.2 h1)]
  · intro h1
    by_contra h2
    push Not at h2
    nlinarith [mul_nonneg hJ.le (sub_nonneg.2 h2)]

/-- With `c≠0` pooling is strictly preferred at every threshold. -/
theorem pool_of_c {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) (hc0 : c ≠ 0) :
    GV P lam x c t < GP P lam x c t := by
  rw [H.GV_lt_GP_iff ht, H.cD hc0]
  exact mul_pos H.hlam (Gam_pos P (H.qmem ht).1 (H.qmem ht).2)

/-- With `u≠a` the reserve is strictly preferred at every threshold. -/
theorem vick_of_u {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) (hu : a ≠ erU x c) :
    GP P lam x c t < GV P lam x c t := by
  rw [H.GP_lt_GV_iff ht]
  have h1 := H.lam_Gam_x
  rw [H.uT hu, mul_zero, zero_div] at h1
  have h2 := Gam_strictAntiOn P ⟨H.hx, H.hx1⟩ (H.qmem ht) (qs_mem H.hx H.hc ht).1
  linarith [mul_lt_mul_of_pos_left h2 H.hlam]

/-- The two branches cross at most once. -/
theorem countable_ties : {t ∈ Set.Ioo (erU x c) 1 | GV P lam x c t = GP P lam x c t}.Countable := by
  refine Set.Subsingleton.countable fun s hs t ht => ?_
  refine H.cmp_strictMonoOn.injOn hs.1 ht.1 ?_
  have h1 := H.GP_sub_GV hs.1
  have h2 := H.GP_sub_GV ht.1
  rw [hs.2, sub_self, mul_zero] at h1
  rw [ht.2, sub_self, mul_zero] at h2
  rw [← h1, ← h2]

/-! ### Bounds and differential equations -/

theorem GV_pos {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : 0 < GV P lam x c t :=
  mul_pos H.hlam (HV_pos P (H.qmem ht).1 (H.qmem ht).2)

theorem GP_le {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    GP P lam x c t ≤ lam * HP P (qs x c t) := by
  have := div_nonneg H.hD (J_pos P (H.qmem ht).1.le (H.qmem ht).2).le
  unfold GP; linarith

theorem Gthr_pos {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) : 0 < Gthr P lam x c t := by
  rw [Gthr_eq ht]; exact (H.GV_pos ht).trans_le (le_max_left _ _)

/-- If the pooling constraint binds, the lowest threshold is the floor. -/
theorem floor_of_Delta (h : Delta P lam x = 0) : a = erU x c := by
  by_contra hne
  have h1 := H.lam_Gam_x
  rw [H.uT hne, h, mul_zero, zero_div, sub_zero] at h1
  exact (mul_pos H.hlam (Gam_pos P H.hx H.hx1)).ne' h1

theorem atom_nonneg : 0 ≤ atom P lam x := by
  unfold atom; split_ifs
  · exact mul_nonneg H.hlam.le (HP1_nonneg P)
  · exact le_rfl

theorem atom_lt_one : atom P lam x < 1 := by
  unfold atom; split_ifs with h
  · have hJ := J_pos P H.hx.le H.hx1
    have h1 : lam * HP P x = 1 := by
      unfold Delta at h; unfold HP
      rw [← mul_div_assoc, div_eq_one_iff_eq hJ.ne']; linarith
    rw [← h1]; exact mul_lt_mul_of_pos_left (HP1_lt_HP P H.hx H.hx1) H.hlam
  · exact one_pos

/-- An atom is possible only at the floor. -/
theorem floor_of_atom (h : atom P lam x ≠ 0) : a = erU x c := by
  refine H.floor_of_Delta ?_
  by_contra h1; exact h (by unfold atom; rw [if_neg h1])

theorem Gthr_le {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    Gthr P lam x c t ≤ lam * HP P (qs x c t) := by
  rw [Gthr_eq ht]
  exact max_le (mul_le_mul_of_nonneg_left (HV_lt_HP P (H.qmem ht).1 (H.qmem ht).2).le H.hlam.le)
    (H.GP_le ht)

/-- `h(q)G(t) < λ` on the whole support. -/
theorem h_mul_Gthr_lt {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    h P (qs x c t) * Gthr P lam x c t < lam := by
  have h0 := h_pos P (H.qmem ht).1 (H.qmem ht).2
  have h1 := HP_lt_inv_h P (H.qmem ht).1 (H.qmem ht).2
  rw [lt_div_iff₀ h0] at h1
  nlinarith [mul_le_mul_of_nonneg_left (H.Gthr_le ht) h0.le, mul_lt_mul_of_pos_left h1 H.hlam]

/-- First equation in (A-9). -/
theorem hasDerivAt_GV {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    HasDerivAt (GV P lam x c) ((lam - h P (qs x c t) * GV P lam x c t) / (t - c)) t := by
  have hq := H.qmem ht
  have h0 := (H.tc_pos ht.1.le).ne'
  refine (((hasDerivAt_HV P hq.1 hq.2).comp t
    (hasDerivAt_qs H.hx H.hc ht.1.le)).const_mul lam).congr_deriv ?_
  unfold GV
  have := hq.1.ne'
  field_simp; ring

/-- Second equation in (A-9). -/
theorem hasDerivAt_GP {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    HasDerivAt (GP P lam x c)
      ((lam - h P (qs x c t) * GP P lam x c t) / ((t - c) * gam P (qs x c t))) t := by
  have hq := H.qmem ht
  have h0 := (H.tc_pos ht.1.le).ne'
  have hJ := (J_pos P hq.1.le hq.2).ne'
  have hDq := (D_pos P hq.1.le hq.2).ne'
  have h1q := (sub_pos.2 hq.2).ne'
  have hq0 := hq.1.ne'
  have hg := (gam_pos P hq.1.le hq.2).ne'
  have hqs := hasDerivAt_qs H.hx H.hc ht.1.le
  refine ((((hasDerivAt_HP P hq.1 hq.2).comp t hqs).const_mul lam).sub
    ((hasDerivAt_const t (Delta P lam x)).div ((hasDerivAt_J P _).comp t hqs) hJ)).congr_deriv ?_
  unfold GP
  simp only [Function.comp]
  rw [dD_eq P hq.1 hq.2]
  have eg : gam P (qs x c t) * ((1 - qs x c t) * D P (qs x c t)) = J P (qs x c t) := by
    unfold gam; field_simp
  have e2 : (1 - qs x c t) * D P (qs x c t) / J P (qs x c t) = 1 / gam P (qs x c t) := by
    rw [← eg]; field_simp
  have e3 : (0 * J P (qs x c t) - Delta P lam x * (-((1 - qs x c t) *
      (h P (qs x c t) * D P (qs x c t) / qs x c t)) * (-qs x c t / (t - c)))) /
      J P (qs x c t) ^ 2 = - (Delta P lam x * h P (qs x c t) / (t - c) / J P (qs x c t)) *
        ((1 - qs x c t) * D P (qs x c t) / J P (qs x c t)) := by
    field_simp; ring
  rw [e3, e2]
  field_simp; ring

/-! ### Continuity up to the endpoints -/

omit H in
theorem Gthr_u : Gthr P lam x c (erU x c) = atom P lam x := if_pos le_rfl

theorem Gthr_one : Gthr P lam x c 1 = 1 := by
  have hD := D_pos P H.hx.le H.hx1
  have hJ := J_pos P H.hx.le H.hx1
  unfold Gthr GV GP
  rw [if_neg (not_le.2 H.u_lt_one), qs_one H.hc]
  have h1 : lam * HP P x - Delta P lam x / J P x = 1 := by
    unfold HP Delta; field_simp; ring
  rw [h1, max_eq_right]
  have := H.hT
  rw [HV, ← mul_div_assoc, div_le_one hD]
  unfold Theta at this; linarith

theorem continuousOn_Gthr : ContinuousOn (Gthr P lam x c) (Set.Icc (erU x c) 1) := by
  have hint : ∀ t ∈ Set.Ioc (erU x c) 1, ContinuousWithinAt (Gthr P lam x c) (Set.Icc (erU x c) 1) t := by
    intro t ht
    have hq0 := qs_pos H.hx H.hc ht.1.le
    have hq1 : qs x c t < 1 := by
      have := qs_strictAntiOn H.hx H.hc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.1.le) ht.1
      rwa [qs_u H.hx H.hc] at this
    have hqs := (hasDerivAt_qs H.hx H.hc ht.1.le).continuousAt
    have h1 : ContinuousAt (GV P lam x c) t :=
      (ContinuousAt.comp (f := qs x c) (g := HV P)
        (hasDerivAt_HV P hq0 hq1).continuousAt hqs).const_mul lam
    have h2 : ContinuousAt (GP P lam x c) t :=
      ((ContinuousAt.comp (f := qs x c) (g := HP P)
        (hasDerivAt_HP P hq0 hq1).continuousAt hqs).const_mul lam).sub
      (continuousAt_const.div (ContinuousAt.comp (f := qs x c) (g := J P)
        (continuous_J P).continuousAt hqs) (J_pos P hq0.le hq1).ne')
    have h3 : ContinuousAt (Gthr P lam x c) t := by
      have h4 : ContinuousAt (fun t => max (GV P lam x c t) (GP P lam x c t)) t := Tendsto.max h1 h2
      refine h4.congr ?_
      filter_upwards [Ioi_mem_nhds ht.1] with z hz using (if_neg (not_le.2 hz)).symm
    exact h3.continuousWithinAt
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    rw [ContinuousWithinAt, Gthr_u]
    have h3 : Tendsto (qs x c) (𝓝[>] (erU x c)) (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := (hasDerivAt_qs H.hx H.hc (t := erU x c) le_rfl).continuousAt.tendsto
        rw [qs_u H.hx H.hc] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT H.u_lt_one] with t ht using (H.qmem ht).2
    have h5 : Tendsto (Gthr P lam x c) (𝓝[>] (erU x c)) (𝓝 (atom P lam x)) := by
      by_cases hΔ : Delta P lam x = 0
      · have h4 : Tendsto (fun t => lam * HP P (qs x c t)) (𝓝[>] (erU x c)) (𝓝 (lam * HP1 P)) :=
          ((tendsto_HP_one P).comp h3).const_mul lam
        unfold atom; rw [if_pos hΔ]
        refine h4.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT H.u_lt_one] with t ht
        rw [Gthr_eq ht]; unfold GV GP; rw [hΔ, zero_div, sub_zero, max_eq_right]
        exact mul_le_mul_of_nonneg_left (HV_lt_HP P (H.qmem ht).1 (H.qmem ht).2).le H.hlam.le
      · have h4 : Tendsto (fun t => lam * HV P (qs x c t)) (𝓝[>] (erU x c)) (𝓝 0) := by
          simpa using ((tendsto_HV_one P).comp h3).const_mul lam
        unfold atom; rw [if_neg hΔ]
        refine h4.congr' ?_
        have hpos : 0 < Delta P lam x := lt_of_le_of_ne H.hD (Ne.symm hΔ)
        have h7 : Tendsto (fun q => lam * (I P q - L P q)) (𝓝 1) (𝓝 0) := by
          have := (((hasDerivAt_I P one_pos).continuousAt).sub (continuous_L P).continuousAt).tendsto
          simpa [I_one, L_one] using this.const_mul lam
        have h8 := (h7.mono_left nhdsWithin_le_nhds).comp h3
        filter_upwards [Ioo_mem_nhdsGT H.u_lt_one, h8.eventually_lt_const hpos] with t ht h9
        rw [Gthr_eq ht, max_eq_left]
        · rfl
        · have hJ := J_pos P (H.qmem ht).1.le (H.qmem ht).2
          refine le_trans ?_ (H.GV_pos ht).le
          have e : GP P lam x c t = (lam * (I P (qs x c t) - L P (qs x c t)) - Delta P lam x) /
              J P (qs x c t) := by unfold GP HP; ring
          rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by simp only [Function.comp] at h9; linarith) hJ.le
    have h6 : Set.Icc (erU x c) 1 ⊆ insert (erU x c) (Set.Ioi (erU x c)) := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h6)
    rw [nhdsWithin_insert, tendsto_sup]
    refine ⟨?_, h5⟩
    rw [← Gthr_u (P := P) (lam := lam) (x := x) (c := c)]; exact tendsto_pure_nhds _ _
  · exact hint t ⟨h, ht.2⟩

end ThrHyp

/-! ### Densities for a format rule `S` -/

/-- A measurable rule: thresholds in `S` use Vickrey, the others pool. It must follow the larger term
in (A-5); ties are free. -/
structure FormatRule (P : Par) (lam x c : ℝ) (S : Set ℝ) : Prop where
  meas : MeasurableSet S
  vick : ∀ t ∈ Set.Ioo (erU x c) 1, GP P lam x c t < GV P lam x c t → t ∈ S
  pool : ∀ t ∈ Set.Ioo (erU x c) 1, GV P lam x c t < GP P lam x c t → t ∉ S

open Classical in
/-- Unconditional density of the threshold together with the Vickrey format. -/
noncomputable def dV (P : Par) (lam x c : ℝ) (S : Set ℝ) (t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (erU x c) 1 ∩ S then (lam - h P (qs x c t) * GV P lam x c t) / (t - c) else 0

open Classical in
/-- Unconditional density of the threshold together with the pooling format. -/
noncomputable def dP (P : Par) (lam x c : ℝ) (S : Set ℝ) (t : ℝ) : ℝ :=
  if t ∈ Set.Ioo (erU x c) 1 ∩ Sᶜ then
    (lam - h P (qs x c t) * GP P lam x c t) / ((t - c) * gam P (qs x c t)) else 0

namespace ThrHyp
variable (H : ThrHyp P lam a x c) {S : Set ℝ}
include H

omit H in
theorem gv_of_mem (hS : FormatRule P lam x c S) {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) (h : t ∈ S) :
    GP P lam x c t ≤ GV P lam x c t := by
  by_contra h1; exact hS.pool t ht (not_le.1 h1) h

omit H in
theorem gp_of_notMem (hS : FormatRule P lam x c S) {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1)
    (h : t ∉ S) : GV P lam x c t ≤ GP P lam x c t := by
  by_contra h1; exact h (hS.vick t ht (not_le.1 h1))

theorem dV_nonneg (t : ℝ) : 0 ≤ dV P lam x c S t := by
  unfold dV; split_ifs with h
  · have h0 := h_pos P (H.qmem h.1).1 (H.qmem h.1).2
    refine div_nonneg ?_ (H.tc_pos h.1.1.le).le
    have := mul_le_mul_of_nonneg_left (le_max_left (GV P lam x c t) (GP P lam x c t)) h0.le
    have h2 := H.h_mul_Gthr_lt h.1
    rw [Gthr_eq h.1] at h2; linarith
  · exact le_rfl

theorem dP_nonneg (t : ℝ) : 0 ≤ dP P lam x c S t := by
  unfold dP; split_ifs with h
  · have h0 := h_pos P (H.qmem h.1).1 (H.qmem h.1).2
    refine div_nonneg ?_ (mul_nonneg (H.tc_pos h.1.1.le).le
      (gam_pos P (H.qmem h.1).1.le (H.qmem h.1).2).le)
    have := mul_le_mul_of_nonneg_left (le_max_right (GV P lam x c t) (GP P lam x c t)) h0.le
    have h2 := H.h_mul_Gthr_lt h.1
    rw [Gthr_eq h.1] at h2; linarith
  · exact le_rfl

omit H in
theorem measurable_piece {f : ℝ → ℝ} {T : Set ℝ} [DecidablePred (· ∈ T)] (hT : MeasurableSet T)
    (hf : ContinuousOn f T) : Measurable fun t => if t ∈ T then f t else 0 := by
  have := ContinuousOn.measurable_piecewise (f := f) (g := fun _ => (0 : ℝ)) hf continuousOn_const hT
  exact this

theorem continuousOn_h_qs : ContinuousOn (fun t => h P (qs x c t)) (Set.Ioo (erU x c) 1) :=
  (continuousOn_h P).comp ((continuousOn_qs H.hx H.hc).mono fun _ ht => ht.1.le)
    fun t ht => ⟨(H.qmem ht).1.le, (H.qmem ht).2⟩

theorem measurable_dV (hS : MeasurableSet S) : Measurable (dV P lam x c S) := by
  classical
  refine measurable_piece (measurableSet_Ioo.inter hS) (ContinuousOn.mono ?_ Set.inter_subset_left)
  exact (continuousOn_const.sub (H.continuousOn_h_qs.mul fun t ht =>
    (H.hasDerivAt_GV ht).continuousAt.continuousWithinAt)).div (by fun_prop)
    fun t ht => (H.tc_pos ht.1.le).ne'

theorem continuousOn_gam_qs : ContinuousOn (fun t => gam P (qs x c t)) (Set.Ioo (erU x c) 1) := by
  have hq : ContinuousOn (qs x c) (Set.Ioo (erU x c) 1) :=
    (continuousOn_qs H.hx H.hc).mono fun _ ht => ht.1.le
  exact ((continuous_J P).comp_continuousOn hq).div ((continuousOn_const.sub hq).mul
    ((continuous_D P).comp_continuousOn hq)) fun t ht => (mul_pos (sub_pos.2 (H.qmem ht).2)
      (D_pos P (H.qmem ht).1.le (H.qmem ht).2)).ne'

theorem measurable_dP (hS : MeasurableSet S) : Measurable (dP P lam x c S) := by
  classical
  refine measurable_piece (measurableSet_Ioo.inter hS.compl)
    (ContinuousOn.mono ?_ Set.inter_subset_left)
  refine (continuousOn_const.sub (H.continuousOn_h_qs.mul fun t ht =>
    (H.hasDerivAt_GP ht).continuousAt.continuousWithinAt)).div
    ((by fun_prop : ContinuousOn (fun t => t - c) _).mul H.continuousOn_gam_qs)
    fun t ht => (mul_pos (H.tc_pos ht.1.le) (gam_pos P (H.qmem ht).1.le (H.qmem ht).2)).ne'

/-- A bound on both densities away from the lowest threshold. -/
theorem dens_bound (hS : FormatRule P lam x c S) {t₀ : ℝ} (h0 : t₀ ∈ Set.Ioo (erU x c) 1) {t : ℝ}
    (ht : t₀ ≤ t) : dV P lam x c S t + dP P lam x c S t ≤
      lam / ((erU x c - c) * ((1 - qs x c t₀) * gam P 0)) := by
  have hg0 : 0 < gam P 0 := gam_pos P le_rfl zero_lt_one
  have hq0 := H.qmem h0
  have hu0 : 0 < erU x c - c := H.tc_pos le_rfl
  have hδ : 0 < (1 - qs x c t₀) * gam P 0 := mul_pos (sub_pos.2 hq0.2) hg0
  by_cases ht1 : t ∈ Set.Ioo (erU x c) 1
  swap
  · unfold dV dP
    rw [if_neg (fun h => ht1 h.1), if_neg (fun h => ht1 h.1), add_zero]
    exact (div_pos H.hlam (mul_pos hu0 hδ)).le
  have hq := H.qmem ht1
  have hh := h_pos P hq.1 hq.2
  have htc := H.tc_pos ht1.1.le
  have hqle : qs x c t ≤ qs x c t₀ :=
    (qs_strictAntiOn H.hx H.hc).antitoneOn (Set.mem_Ici.2 h0.1.le) (Set.mem_Ici.2 ht1.1.le) ht
  have hge : (1 - qs x c t₀) * gam P 0 ≤ gam P (qs x c t) := by
    have h1 := (gam_div_strictMonoOn P).monotoneOn ⟨le_rfl, zero_lt_one⟩ ⟨hq.1.le, hq.2⟩ hq.1.le
    simp only [sub_zero, div_one] at h1
    rw [le_div_iff₀ (sub_pos.2 hq.2)] at h1
    nlinarith
  have hle1 : gam P (qs x c t) ≤ 1 := by
    unfold gam
    rw [div_le_one (mul_pos (sub_pos.2 hq.2) (D_pos P hq.1.le hq.2)), J_eq]
    linarith [L_pos P hq.1.le hq.2]
  have hkey : ∀ y, 0 ≤ y → ∀ g, (1 - qs x c t₀) * gam P 0 ≤ g →
      (lam - h P (qs x c t) * y) / ((t - c) * g) ≤
        lam / ((erU x c - c) * ((1 - qs x c t₀) * gam P 0)) := by
    intro y hy g hg
    have h1 : (lam - h P (qs x c t) * y) / ((t - c) * g) ≤ lam / ((t - c) * g) :=
      div_le_div_of_nonneg_right (by linarith [mul_nonneg hh.le hy])
        (mul_pos htc (hδ.trans_le hg)).le
    refine h1.trans (div_le_div_of_nonneg_left H.hlam.le (mul_pos hu0 hδ) ?_)
    exact mul_le_mul (by linarith [ht1.1]) hg hδ.le htc.le
  have hG := (H.GV_pos ht1).le
  unfold dV dP
  by_cases hs : t ∈ S
  · rw [if_pos ⟨ht1, hs⟩, if_neg (fun h => h.2 hs), add_zero]
    have := hkey _ hG 1 (hge.trans hle1)
    rwa [mul_one] at this
  · rw [if_neg (fun h => hs h.2), if_pos ⟨ht1, hs⟩, zero_add]
    exact hkey _ (hG.trans (gp_of_notMem hS ht1 hs)) _ hge

theorem hasDerivAt_Gthr (hS : FormatRule P lam x c S) {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1)
    (hne : GV P lam x c t ≠ GP P lam x c t) :
    HasDerivAt (Gthr P lam x c) (dV P lam x c S t + dP P lam x c S t) t := by
  have cV := (H.hasDerivAt_GV ht).continuousAt
  have cP := (H.hasDerivAt_GP ht).continuousAt
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have hs := hS.pool t ht h1
    have e : Gthr P lam x c =ᶠ[𝓝 t] GP P lam x c := by
      filter_upwards [cV.eventually_lt cP h1, Ioo_mem_nhds ht.1 ht.2] with z hz hz1
      rw [Gthr_eq hz1]; exact max_eq_right hz.le
    refine ((H.hasDerivAt_GP ht).congr_of_eventuallyEq e).congr_deriv ?_
    unfold dV dP; rw [if_neg (fun h => hs h.2), if_pos ⟨ht, hs⟩, zero_add]
  · have hs := hS.vick t ht h1
    have e : Gthr P lam x c =ᶠ[𝓝 t] GV P lam x c := by
      filter_upwards [cP.eventually_lt cV h1, Ioo_mem_nhds ht.1 ht.2] with z hz hz1
      rw [Gthr_eq hz1]; exact max_eq_left hz.le
    refine ((H.hasDerivAt_GV ht).congr_of_eventuallyEq e).congr_deriv ?_
    unfold dV dP; rw [if_pos ⟨ht, hs⟩, if_neg (fun h => h.2 hs), add_zero]

theorem integrableOn_right (hS : FormatRule P lam x c S) {p : ℝ} (hp : p ∈ Set.Ioo (erU x c) 1) (t : ℝ) :
    IntegrableOn (fun t => dV P lam x c S t + dP P lam x c S t) (Set.Ioc p t) := by
  refine Integrable.of_bound (C := lam / ((erU x c - c) * ((1 - qs x c p) * gam P 0)))
    ((H.measurable_dV hS.meas).add (H.measurable_dP hS.meas)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (H.dV_nonneg s) (H.dP_nonneg s))]
  exact H.dens_bound hS hp hs.1.le

/-- The densities integrate to `G` away from the lowest threshold. -/
theorem integral_dens_part_eq (hS : FormatRule P lam x c S) {p t : ℝ} (hp : p ∈ Set.Ioo (erU x c) 1)
    (hpt : p ≤ t) (ht : t ≤ 1) :
    ∫ s in p..t, (dV P lam x c S s + dP P lam x c S s) = Gthr P lam x c t - Gthr P lam x c p := by
  refine integral_eq_of_hasDerivAt_off_countable_of_le (Gthr P lam x c) _ hpt H.countable_ties
    (H.continuousOn_Gthr.mono (Set.Icc_subset_Icc hp.1.le ht)) (fun s hs => ?_) ?_
  · have hs1 : s ∈ Set.Ioo (erU x c) 1 := ⟨hp.1.trans hs.1.1, hs.1.2.trans_le ht⟩
    exact H.hasDerivAt_Gthr hS hs1 fun h => hs.2 ⟨hs1, h⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hpt).2 (H.integrableOn_right hS hp t)

/-- The densities are integrable although they need not be bounded near the lowest threshold. -/
theorem integrable_dens (hS : FormatRule P lam x c S) :
    Integrable (fun t => dV P lam x c S t + dP P lam x c S t) := by
  have h1 : IntegrableOn (fun t => dV P lam x c S t + dP P lam x c S t) (Set.Ioc (erU x c) 1) := by
    have hu := H.u_lt_one
    set w : ℕ → ℝ := fun i => erU x c + (1 - erU x c) / (i + 2) with hw
    have hw0 : ∀ i, w i ∈ Set.Ioo (erU x c) 1 := by
      intro i
      have h2 : (0 : ℝ) < i + 2 := by positivity
      have h3 : (1 - erU x c) / ((i : ℝ) + 2) < 1 - erU x c :=
        div_lt_self (by linarith) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      exact ⟨by simp only [hw]; linarith [div_pos (sub_pos.2 hu) h2], by simp only [hw]; linarith⟩
    have hlim : Tendsto w atTop (𝓝 (erU x c)) := by
      have h2 : Tendsto (fun i : ℕ => (i : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa using (h2.const_div_atTop (1 - erU x c)).const_add (erU x c)
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := 1) (a := w) (l := atTop)
      (fun i => H.integrableOn_right hS (hw0 i) 1) hlim (Eventually.of_forall fun i => ?_)
    have h3 : ∀ t, ‖dV P lam x c S t + dP P lam x c S t‖ = dV P lam x c S t + dP P lam x c S t :=
      fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (H.dV_nonneg t) (H.dP_nonneg t))]
    simp only [h3]
    rw [← intervalIntegral.integral_of_le (hw0 i).2.le,
      H.integral_dens_part_eq hS (hw0 i) (hw0 i).2.le le_rfl, H.Gthr_one]
    linarith [H.Gthr_pos (hw0 i)]
  refine h1.integrable_of_forall_notMem_eq_zero fun t ht => ?_
  have : t ∉ Set.Ioo (erU x c) 1 := fun h => ht ⟨h.1, h.2.le⟩
  unfold dV dP; rw [if_neg (fun h => this h.1), if_neg (fun h => this h.1), add_zero]

theorem integrableOn_dV (hS : FormatRule P lam x c S) (p q : ℝ) :
    IntegrableOn (dV P lam x c S) (Set.Ioo p q) :=
  ((H.integrable_dens hS).mono' (H.measurable_dV hS.meas).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (H.dV_nonneg t)]
      linarith [H.dP_nonneg (S := S) t])).integrableOn

theorem integrableOn_dP (hS : FormatRule P lam x c S) (p q : ℝ) :
    IntegrableOn (dP P lam x c S) (Set.Ioo p q) :=
  ((H.integrable_dens hS).mono' (H.measurable_dP hS.meas).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (H.dP_nonneg t)]
      linarith [H.dV_nonneg (S := S) t])).integrableOn

theorem ii_dens (hS : FormatRule P lam x c S) (p q : ℝ) :
    IntervalIntegrable (fun t => dV P lam x c S t + dP P lam x c S t) volume p q :=
  (H.integrable_dens hS).intervalIntegrable

/-- The densities integrate to `G`. -/
theorem integral_dens_eq (hS : FormatRule P lam x c S) {t : ℝ} (ht : t ∈ Set.Icc (erU x c) 1) :
    ∫ s in (erU x c)..t, (dV P lam x c S s + dP P lam x c S s) =
      Gthr P lam x c t - atom P lam x := by
  have := integral_eq_of_hasDerivAt_off_countable_of_le (Gthr P lam x c) _ ht.1 H.countable_ties
    (H.continuousOn_Gthr.mono (Set.Icc_subset_Icc_right ht.2)) (fun s hs => ?_) (H.ii_dens hS _ _)
  · rw [this, Gthr_u]
  · have hs1 : s ∈ Set.Ioo (erU x c) 1 := ⟨hs.1.1, hs.1.2.trans_le ht.2⟩
    exact H.hasDerivAt_Gthr hS hs1 fun h => hs.2 ⟨hs1, h⟩

theorem integral_dens_low (hS : FormatRule P lam x c S) :
    ∫ s in a..(erU x c), (dV P lam x c S s + dP P lam x c S s) = 0 := by
  rw [intervalIntegral.integral_of_le H.ha]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have : t ∉ Set.Ioo (erU x c) 1 := fun h => not_lt.2 ht.2 h.1
  unfold dV dP; rw [if_neg (fun h => this h.1), if_neg (fun h => this h.1), add_zero]

theorem integral_dens_total (hS : FormatRule P lam x c S) :
    atom P lam x + ∫ s in a..1, (dV P lam x c S s + dP P lam x c S s) = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (H.ii_dens hS a (erU x c))
    (H.ii_dens hS _ _), H.integral_dens_low hS,
    H.integral_dens_eq hS ⟨H.u_lt_one.le, le_rfl⟩, H.Gthr_one]; ring

end ThrHyp

/-- The seller's lottery of Section 4.3 for a format rule `S`. -/
noncomputable def thrLottery {P : Par} {lam a x c : ℝ} {S : Set ℝ} (H : ThrHyp P lam a x c)
    (hS : FormatRule P lam x c S) : Lottery a 1 :=
  Lottery.ofDensities (H.ha.trans H.u_lt_one.le) (atom P lam x) (dV P lam x c S) (dP P lam x c S) H.atom_nonneg
    (H.measurable_dV hS.meas) (H.measurable_dP hS.meas) H.dV_nonneg H.dP_nonneg
    (H.integrableOn_dV hS a 1) (H.integrableOn_dP hS a 1) (H.integral_dens_total hS)

namespace ThrHyp
variable (H : ThrHyp P lam a x c) {S : Set ℝ} (hS : FormatRule P lam x c S)

theorem has : (thrLottery H hS).HasDensities (atom P lam x) (dV P lam x c S) (dP P lam x c S) :=
  Lottery.ofDensities_has _ _ _ _ _ _ _ _ _ _ _ _

/-- The combined threshold CDF of the lottery is `G`. -/
theorem cdf_eq_Gthr {t : ℝ} (ht : t ∈ Set.Ico (erU x c) 1) :
    (thrLottery H hS).cdf t = Gthr P lam x c t := by
  rw [(H.has hS).cdf_eq ⟨H.ha.trans ht.1, ht.2⟩, ← intervalIntegral.integral_add_adjacent_intervals
    (H.ii_dens hS _ _) (H.ii_dens hS _ _), H.integral_dens_low hS,
    H.integral_dens_eq hS ⟨ht.1, ht.2.le⟩]; ring

theorem cdf_low {t : ℝ} (hat : a ≤ t) (ht : t < erU x c) : (thrLottery H hS).cdf t = 0 := by
  have h0 : atom P lam x = 0 := by
    by_contra h; exact absurd (H.floor_of_atom h) (hat.trans_lt ht).ne
  have h1 : (thrLottery H hS).cdf t ≤ (thrLottery H hS).cdf (erU x c) :=
    measureReal_mono (Iic_subset_Iic.2 ht.le)
  rw [H.cdf_eq_Gthr hS ⟨le_rfl, H.u_lt_one⟩, Gthr_u, h0] at h1
  exact le_antisymm h1 measureReal_nonneg

include H hS in
/-- The slope (A-8) vanishes at the target tail. -/
theorem slope_zero {t : ℝ} (ht : t ∈ Set.Ioo (erU x c) 1) :
    slope P lam (t * dV P lam x c S t) ((t - a) * dP P lam x c S t) (Gthr P lam x c t)
      (qs x c t) = 0 := by
  have htc := (H.tc_pos ht.1.le).ne'
  have hq := H.qmem ht
  have hg := (gam_pos P hq.1.le hq.2).ne'
  have h1q := (sub_pos.2 hq.2).ne'
  unfold slope dV dP
  by_cases hs : t ∈ S
  · rw [if_pos ⟨ht, hs⟩, if_neg (fun h => h.2 hs)]
    have hle := gv_of_mem hS ht hs
    have hc0 : c = 0 := by
      by_contra hc; exact absurd (H.pool_of_c ht hc) (not_lt.2 hle)
    have e : t * ((lam - h P (qs x c t) * GV P lam x c t) / (t - c)) =
        lam - h P (qs x c t) * GV P lam x c t := by
      have h2 : t = t - c := by rw [hc0, sub_zero]
      nth_rewrite 1 [h2]
      exact mul_div_cancel₀ _ htc
    rw [Gthr_eq ht, max_eq_left hle, e]; ring
  · rw [if_neg (fun h => hs h.2), if_pos ⟨ht, hs⟩]
    have hle := gp_of_notMem hS ht hs
    have hu : a = erU x c := by
      by_contra hu; exact absurd (H.vick_of_u ht hu) (not_lt.2 hle)
    rw [Gthr_eq ht, max_eq_right hle]
    have h3 : t - a = (t - c) * (1 - qs x c t) := by
      rw [hu]; unfold erU qs; field_simp; ring
    rw [h3]; field_simp; ring

/-- `F⋆` is the unique worst law for the lottery. -/
theorem worst {F : Measure ℝ} (hF : IsLaw a 1 F) :
    lotLoss P a 1 lam (thrLottery H hS) F ≤ lotLoss P a 1 lam (thrLottery H hS) (erLaw x c) ∧
      (lotLoss P a 1 lam (thrLottery H hS) F = lotLoss P a 1 lam (thrLottery H hS) (erLaw x c) →
        F = erLaw x c) := by
  refine worst_of_control (H.has hS) H.hlam H.hx H.hx1.le H.hc H.ha (fun t ht => ?_) ?_ hF
  · have : t ∉ Set.Ioo (erU x c) 1 := fun h => not_lt.2 ht.2.le h.1
    refine ⟨?_, ?_, H.cdf_low hS ht.1.le ht.2⟩
    · unfold dV; rw [if_neg (fun h => this h.1)]
    · unfold dP; rw [if_neg (fun h => this h.1)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [H.cdf_eq_Gthr hS ⟨ht.1.le, ht.2⟩]
    exact ⟨H.Gthr_pos ht, H.slope_zero hS ht⟩

/-- Where the Vickrey thresholds are: in `S`, or at the floor if there is an atom. -/
theorem ae_KV : ∀ᵐ s ∂(thrLottery H hS).KV,
    s ∈ Set.Ioo (erU x c) 1 ∩ S ∨ (atom P lam x ≠ 0 ∧ s = a) := by
  have hm : MeasurableSet (Set.Ioo (erU x c) 1 ∩ S)ᶜ := (measurableSet_Ioo.inter hS.meas).compl
  rw [(H.has hS).eqV, ae_add_measure_iff]
  constructor
  · by_cases h : atom P lam x = 0
    · rw [h]; simp
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]
      exact Or.inr ⟨h, rfl⟩
  · have : ∀ᵐ s ∂((volume.restrict (Set.Ioo a 1)).withDensity
        fun t => ENNReal.ofReal (dV P lam x c S t)), s ∈ Set.Ioo (erU x c) 1 ∩ S := by
      rw [ae_iff]
      change (_ : Measure ℝ) (Set.Ioo (erU x c) 1 ∩ S)ᶜ = 0
      rw [withDensity_apply _ hm]
      refine (setLIntegral_congr_fun hm fun t ht => ?_).trans (lintegral_zero)
      unfold dV; rw [if_neg ht]; simp
    exact this.mono fun s hs => Or.inl hs

/-- Where the pooling thresholds are. -/
theorem ae_KP : ∀ᵐ s ∂(thrLottery H hS).KP, s ∈ Set.Ioo (erU x c) 1 ∩ Sᶜ := by
  have hm : MeasurableSet (Set.Ioo (erU x c) 1 ∩ Sᶜ)ᶜ := (measurableSet_Ioo.inter hS.meas.compl).compl
  rw [ae_iff, (H.has hS).eqP]
  change (_ : Measure ℝ) (Set.Ioo (erU x c) 1 ∩ Sᶜ)ᶜ = 0
  rw [withDensity_apply _ hm]
  refine (setLIntegral_congr_fun hm fun t ht => ?_).trans (lintegral_zero)
  unfold dP; rw [if_neg ht]; simp

/-- The loss at `F⋆` equals `Ψ`. -/
theorem lotLoss_star : lotLoss P a 1 lam (thrLottery H hS) (erLaw x c) = psi P lam x c := by
  refine lotLoss_erLaw H.hx H.hx1.le H.hc H.ha _ ?_ ?_
  · filter_upwards [H.ae_KV hS] with s hs
    rcases hs with hs | ⟨ha, rfl⟩
    · have hc0 : c = 0 := by
        by_contra hc; exact absurd (H.pool_of_c hs.1 hc) (not_lt.2 (gv_of_mem hS hs.1 hs.2))
      exact ⟨⟨hs.1.1.le, hs.1.2.le⟩, Or.inl hc0⟩
    · rw [H.floor_of_atom ha]
      exact ⟨⟨le_rfl, H.u_lt_one.le⟩, Or.inr (qs_u H.hx H.hc)⟩
  · filter_upwards [H.ae_KP hS] with s hs
    refine ⟨⟨hs.1.1.le, hs.1.2.le⟩, ?_⟩
    by_contra hu; exact absurd (H.vick_of_u hs.1 hu) (not_lt.2 (gp_of_notMem hS hs.1 hs.2))

end ThrHyp


end RMUA.Dem
