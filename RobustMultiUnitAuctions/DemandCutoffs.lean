import RobustMultiUnitAuctions.DemandThreshold
import RobustMultiUnitAuctions.FullSupply

/-!
# The cutoffs when buyers want several units (Appendix A.3)

The lower cutoff solves `λ H_V = 1`. The upper cutoff solves `λ H_P = 1` if that equation has a solution
in `(0,1)`, and is set to one otherwise. The last section compares them with the cutoffs for `⌊k/d⌋`
and `⌊k/d⌋+1` units under unit demand.
-/

namespace RMUA.Dem
open Finset MeasureTheory Set Filter Topology

variable {P : Par} {a x c lam : ℝ}

open Classical in
/-- The cutoff `a̲`. -/
noncomputable def aLow (P : Par) (lam : ℝ) : ℝ :=
  if h : ∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HV P q = 1 then h.choose else 0

open Classical in
/-- The cutoff `a̅`, equal to one if `λ H_P = 1` has no solution. -/
noncomputable def aHigh (P : Par) (lam : ℝ) : ℝ :=
  if h : ∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HP P q = 1 then h.choose else 1

section cut
variable (hlam : 0 < lam)
include hlam

theorem existsUnique_aLow : ∃! q, q ∈ Set.Ioo (0 : ℝ) 1 ∧ lam * HV P q = 1 := by
  have := existsUnique_of_antitone (continuousOn_HV P) (HV_strictAntiOn P)
    (tendsto_HV_zero P) (tendsto_HV_one P) (inv_pos.2 hlam)
  simpa only [eq_inv_iff_mul hlam] using this

theorem aLow_spec : aLow P lam ∈ Set.Ioo (0 : ℝ) 1 ∧ lam * HV P (aLow P lam) = 1 := by
  have h : ∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HV P q = 1 := (existsUnique_aLow hlam).exists
  unfold aLow; rw [dif_pos h]; exact h.choose_spec

omit hlam in
theorem rho_exists_iff (hlam : 0 < lam) :
    (∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HP P q = 1) ↔ lam * HP1 P < 1 := by
  constructor
  · rintro ⟨q, hq, h⟩
    rw [← h]; exact mul_lt_mul_of_pos_left (HP1_lt_HP P hq.1 hq.2) hlam
  · intro h
    -- shift the function so that its limit at one is zero
    have h1 : 0 < lam⁻¹ - HP1 P := by
      rw [sub_pos, ← one_div, lt_div_iff₀ hlam]; linarith
    obtain ⟨q, ⟨hq, hq1⟩, -⟩ := existsUnique_of_antitone (f := fun q => HP P q - HP1 P)
      ((continuousOn_HP P).sub continuousOn_const)
      (fun s hs t ht hst => sub_lt_sub_right (HP_strictAntiOn P hs ht hst) _)
      (tendsto_atTop_add_const_right _ _ (tendsto_HP_zero P))
      (by simpa using (tendsto_HP_one P).sub_const (HP1 P)) h1
    exact ⟨q, hq, by rw [← eq_inv_iff_mul hlam]; linarith⟩

omit hlam in
theorem aHigh_spec (h1 : aHigh P lam < 1) :
    aHigh P lam ∈ Set.Ioo (0 : ℝ) 1 ∧ lam * HP P (aHigh P lam) = 1 := by
  have h : ∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HP P q = 1 := by
    by_contra h; unfold aHigh at h1; rw [dif_neg h] at h1; exact lt_irrefl _ h1
  unfold aHigh; rw [dif_pos h]; exact h.choose_spec

/-- The exceptional case. The upper cutoff equals one exactly if `λ H_P(1) ≥ 1`. -/
theorem aHigh_eq_one_iff : aHigh P lam = 1 ↔ 1 ≤ lam * HP1 P := by
  rw [← not_lt, ← rho_exists_iff hlam]
  constructor
  · intro h1 h
    have := h.choose_spec.1.2
    unfold aHigh at h1; rw [dif_pos h] at h1; linarith
  · intro h; unfold aHigh; rw [dif_neg h]

omit hlam in
theorem aHigh_mem : 0 < aHigh P lam ∧ aHigh P lam ≤ 1 := by
  by_cases h : ∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HP P q = 1
  · have := h.choose_spec.1
    unfold aHigh; rw [dif_pos h]; exact ⟨this.1, this.2.le⟩
  · unfold aHigh; rw [dif_neg h]; exact ⟨one_pos, le_rfl⟩

omit hlam in
theorem Theta_eq {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Theta P lam q = D P q * (1 - lam * HV P q) := by
  have := (D_pos P h0 h1).ne'
  unfold Theta HV; field_simp

omit hlam in
theorem Delta_eq {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Delta P lam q = J P q * (lam * HP P q - 1) := by
  have := (J_pos P h0 h1).ne'
  unfold Delta HP; field_simp

theorem Theta_aLow : Theta P lam (aLow P lam) = 0 := by
  have h := aLow_spec (P := P) hlam
  rw [Theta_eq h.1.1.le h.1.2, h.2]; ring

omit hlam in
theorem Delta_aHigh (h1 : aHigh P lam < 1) : Delta P lam (aHigh P lam) = 0 := by
  have h := aHigh_spec h1
  rw [Delta_eq h.1.1.le h.1.2, h.2]; ring

/-- The sign of `Θ` is that of `q-a̲`. -/
theorem Theta_pos_iff {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < Theta P lam q ↔ aLow P lam < q := by
  have h := aLow_spec (P := P) hlam
  have hD := D_pos P hq.1.le hq.2
  have := (HV_strictAntiOn P).lt_iff_gt hq h.1
  rw [Theta_eq hq.1.le hq.2, mul_pos_iff_of_pos_left hD, sub_pos, ← this, ← h.2,
    mul_lt_mul_iff_right₀ hlam]

/-- The sign of `Δ` is that of `a̅-q`. -/
theorem Delta_pos_iff {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Delta P lam q ↔ q < aHigh P lam := by
  have hJ := J_pos P hq.1.le hq.2
  rw [Delta_eq hq.1.le hq.2, mul_pos_iff_of_pos_left hJ, sub_pos]
  rcases (aHigh_mem (P := P)).2.lt_or_eq with h1 | h1
  · have h := aHigh_spec h1
    rw [← (HP_strictAntiOn P).lt_iff_gt h.1 hq, ← h.2, mul_lt_mul_iff_right₀ hlam]
  · rw [h1]
    exact iff_of_true (((aHigh_eq_one_iff hlam).1 h1).trans_lt
      (mul_lt_mul_of_pos_left (HP1_lt_HP P hq.1 hq.2) hlam)) hq.2

/-- `0<a̲<a̅`. -/
theorem aLow_lt_aHigh : aLow P lam < aHigh P lam := by
  have h1 := aLow_spec (P := P) hlam
  rw [← Delta_pos_iff hlam h1.1, Delta_eq h1.1.1.le h1.1.2]
  refine mul_pos (J_pos P h1.1.1.le h1.1.2) ?_
  rw [sub_pos, ← h1.2]
  exact mul_lt_mul_of_pos_left (HV_lt_HP P h1.1.1 h1.1.2) hlam

end cut

/-! ### The table in Proposition A-1 -/

/-- The atom `x` in the table. -/
noncomputable def xOpt (P : Par) (lam a : ℝ) : ℝ :=
  if a ≤ aLow P lam then aLow P lam else if a < aHigh P lam then a else aHigh P lam

/-- The lowest threshold `u` in the table. -/
noncomputable def uOpt (P : Par) (lam a : ℝ) : ℝ := if a ≤ aLow P lam then aLow P lam else a

/-- The shift `c` in the table. -/
noncomputable def cOpt (P : Par) (lam a : ℝ) : ℝ :=
  if a < aHigh P lam then 0 else (a - aHigh P lam) / (1 - aHigh P lam)

/-- The value (A-6). -/
noncomputable def Vopt (P : Par) (lam a : ℝ) : ℝ :=
  (lam - 1) * cOpt P lam a * P.κ +
    (1 - cOpt P lam a) * (lam * W P (xOpt P lam a) - A P (xOpt P lam a))

section table
variable (hlam : 0 < lam)
include hlam

theorem table_low (h : a ≤ aLow P lam) :
    xOpt P lam a = aLow P lam ∧ uOpt P lam a = aLow P lam ∧ cOpt P lam a = 0 := by
  have := aLow_lt_aHigh (P := P) hlam
  simp [xOpt, uOpt, cOpt, h, h.trans_lt this]

omit hlam in
theorem table_mid (h : aLow P lam < a) (h' : a < aHigh P lam) :
    xOpt P lam a = a ∧ uOpt P lam a = a ∧ cOpt P lam a = 0 := by
  simp [xOpt, uOpt, cOpt, not_le.2 h, h']

theorem table_high (h : aHigh P lam ≤ a) :
    xOpt P lam a = aHigh P lam ∧ uOpt P lam a = a ∧
      cOpt P lam a = (a - aHigh P lam) / (1 - aHigh P lam) := by
  have h1 := (aLow_lt_aHigh (P := P) hlam).trans_le h
  simp [xOpt, uOpt, cOpt, not_le.2 h1, not_lt.2 h]

theorem erU_table (ha1 : a < 1) : erU (xOpt P lam a) (cOpt P lam a) = uOpt P lam a := by
  rcases le_or_gt a (aLow P lam) with h | h
  · obtain ⟨h1, h2, h3⟩ := table_low hlam h; rw [h1, h2, h3]; simp [erU]
  rcases lt_or_ge a (aHigh P lam) with h' | h'
  · obtain ⟨h1, h2, h3⟩ := table_mid h h'; rw [h1, h2, h3]; simp [erU]
  · obtain ⟨h1, h2, h3⟩ := table_high hlam h'; rw [h1, h2, h3]
    have : 1 - aHigh P lam ≠ 0 := (sub_pos.2 (aHigh_spec (h'.trans_lt ha1)).1.2).ne'
    unfold erU; field_simp; ring

theorem xOpt_mem (ha1 : a < 1) : xOpt P lam a ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr := aLow_spec (P := P) hlam
  rcases le_or_gt a (aLow P lam) with h | h
  · rw [(table_low hlam h).1]; exact hr.1
  rcases lt_or_ge a (aHigh P lam) with h' | h'
  · rw [(table_mid h h').1]; exact ⟨hr.1.1.trans h, ha1⟩
  · rw [(table_high hlam h').1]; exact (aHigh_spec (h'.trans_lt ha1)).1

omit hlam in
theorem cOpt_nonneg (ha1 : a < 1) : 0 ≤ cOpt P lam a := by
  unfold cOpt; split_ifs with h
  · exact le_rfl
  · exact div_nonneg (by linarith [not_lt.1 h]) (sub_pos.2 (aHigh_spec ((not_lt.1 h).trans_lt ha1)).1.2).le

omit hlam in
theorem cOpt_lt_one (ha1 : a < 1) : cOpt P lam a < 1 := by
  unfold cOpt; split_ifs with h
  · exact one_pos
  · rw [div_lt_one (sub_pos.2 (aHigh_spec ((not_lt.1 h).trans_lt ha1)).1.2)]; linarith

omit hlam in
theorem le_uOpt : a ≤ uOpt P lam a := by unfold uOpt; split_ifs with h <;> simp [h]

/-- The slack conditions (A-7). -/
theorem slacks (ha1 : a < 1) :
    0 ≤ Theta P lam (xOpt P lam a) ∧ 0 ≤ Delta P lam (xOpt P lam a) ∧
    (Theta P lam (xOpt P lam a) = 0 ↔ a ≤ aLow P lam) ∧
    (Delta P lam (xOpt P lam a) = 0 ↔ aHigh P lam ≤ a) := by
  have hr := aLow_spec (P := P) hlam
  have hlt := aLow_lt_aHigh (P := P) hlam
  rcases le_or_gt a (aLow P lam) with h | h
  · rw [(table_low hlam h).1, Theta_aLow hlam]
    have := (Delta_pos_iff hlam hr.1).2 hlt
    exact ⟨le_rfl, this.le, by simp [h], by constructor <;> intro h1 <;> linarith⟩
  rcases lt_or_ge a (aHigh P lam) with h' | h'
  · rw [(table_mid h h').1]
    have h0 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1.trans h, ha1⟩
    have h1 := (Theta_pos_iff hlam h0).2 h
    have h2 := (Delta_pos_iff hlam h0).2 h'
    exact ⟨h1.le, h2.le, by constructor <;> intro h3 <;> linarith,
      by constructor <;> intro h3 <;> linarith⟩
  · rw [(table_high hlam h').1, Delta_aHigh (h'.trans_lt ha1)]
    have := (Theta_pos_iff hlam (aHigh_spec (h'.trans_lt ha1)).1).2 hlt
    exact ⟨this.le, le_rfl, by constructor <;> intro h1 <;> linarith, by simp [h']⟩

theorem thrHyp_opt (ha1 : a < 1) : ThrHyp P lam a (xOpt P lam a) (cOpt P lam a) := by
  have hx := xOpt_mem (P := P) (a := a) hlam ha1
  obtain ⟨s1, s2, s3, s4⟩ := slacks (P := P) (a := a) hlam ha1
  refine ⟨hlam, hx.1, hx.2, cOpt_lt_one ha1, ?_, s1, s2, fun h => ?_, fun h => ?_⟩
  · rw [erU_table hlam ha1]; exact le_uOpt
  · rw [s4]; by_contra h1
    exact h (by unfold cOpt; rw [if_pos (not_le.1 h1)])
  · rw [s3]; by_contra h1
    rw [erU_table hlam ha1] at h
    exact h (by unfold uOpt; rw [if_neg h1])

end table


theorem Vopt_eq_psi : Vopt P lam a = psi P lam (xOpt P lam a) (cOpt P lam a) := rfl

/-! ### Comparison with whole numbers of buyers served -/

theorem Theta_avg (q : ℝ) : Theta P lam q = avg P fun k => RMUA.Theta P.n k lam q := by
  unfold Theta D I avg RMUA.Theta; ring

theorem Delta_avg (q : ℝ) : Delta P lam q = avg P fun k => RMUA.Delta P.n k lam q := by
  unfold Delta I L J avg RMUA.Delta; ring

/-- `λ I - D` for `n` units changes sign at `e^{-1/λ}`. -/
theorem Theta_full (hn : 1 ≤ P.n) {q : ℝ} (hq : 0 < q) :
    RMUA.Theta P.n P.n lam q = 1 + lam * Real.log q := by
  unfold RMUA.Theta; rw [D_full hn, I_full hn hq]; ring

theorem I_lt_log {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    RMUA.I n k q < RMUA.D n k q * -Real.log q := by
  have hd : ∀ z ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt
      (fun z => RMUA.D n k z * -Real.log z - RMUA.I n k z) (RMUA.dD n k z * Real.log z) z := by
    intro z hz
    refine (((RMUA.hasDerivAt_D hk z).mul (Real.hasDerivAt_log hz.1.ne').neg).sub
      (RMUA.hasDerivAt_I hz.1)).congr_deriv ?_
    have := hz.1.ne'
    simp only [Pi.neg_apply]
    field_simp; ring
  have ha : StrictAntiOn (fun z => RMUA.D n k z * -Real.log z - RMUA.I n k z) (Set.Icc q 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun z hz => (hd z ⟨h0.trans_le hz.1, hz.2⟩).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Icc] at hz
    have hz0 := h0.trans hz.1
    rw [(hd z ⟨hz0, hz.2.le⟩).deriv]
    exact mul_neg_of_pos_of_neg (RMUA.dD_pos hk hkn hz0 hz.2) (Real.log_neg hz0 hz.2)
  have := ha ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
  simp only [Real.log_one, neg_zero, mul_zero, RMUA.I_one, sub_zero] at this
  linarith

theorem exp_mem (hlam : 0 < lam) : Real.exp (-1 / lam) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) hlam⟩

/-- For `k<n` the lower cutoff is below the one for `n` units, `e^{-1/λ}`. -/
theorem aLow_lt_exp {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    RMUA.aLow n k lam < Real.exp (-1 / lam) := by
  have he := exp_mem hlam
  rw [← RMUA.Theta_pos_iff hk hkn hlam he]
  have := I_lt_log hk hkn he.1 he.2
  rw [Real.log_exp] at this
  have h2 := mul_lt_mul_of_pos_left this hlam
  have h3 : lam * (RMUA.D n k (Real.exp (-1 / lam)) * -(-1 / lam)) =
      RMUA.D n k (Real.exp (-1 / lam)) := by field_simp
  unfold RMUA.Theta; linarith

/-- The lower cutoff for `k` units under unit demand, with the value for `k=n` in Appendix A.2. -/
noncomputable def lowCut (n k : ℕ) (lam : ℝ) : ℝ :=
  if k < n then RMUA.aLow n k lam else Real.exp (-1 / lam)

/-- The upper cutoff for `k` units under unit demand, with the convention for `k=n` in Appendix A.2. -/
noncomputable def highCut (n k : ℕ) (lam : ℝ) : ℝ := if k < n then RMUA.aHigh n k lam else 1

section neighbors
variable (hlam : 0 < lam)
include hlam

/-- If `k` is a multiple of `d`, the cutoffs are those for `k/d` units under unit demand. -/
theorem cutoffs_whole (h : P.θ = 0) :
    aLow P lam = lowCut P.n P.m lam ∧ aHigh P lam = highCut P.n P.m lam := by
  have e : ∀ f, avg P f = f P.m := fun f => by unfold avg; rw [h]; ring
  have hr := aLow_spec (P := P) hlam
  have h1 : lam * HP1 P < 1 := by unfold HP1; rw [h]; simp
  have hρ : aHigh P lam < 1 := lt_of_le_of_ne (aHigh_mem).2 fun h2 =>
    absurd ((aHigh_eq_one_iff hlam).1 h2) (not_le.2 h1)
  have hs := aHigh_spec hρ
  unfold lowCut highCut
  rw [if_pos P.hmn, if_pos P.hmn]
  refine ⟨RMUA.aLow_unique P.hm P.hmn hlam hr.1 ?_, RMUA.aHigh_unique P.hm P.hmn hlam hs.1 ?_⟩
  · have := hr.2; unfold HV I D at this; rwa [e, e] at this
  · have := hs.2; unfold HP I L J at this; rwa [e, e, e] at this

/-- Otherwise the lower cutoff lies strictly between those for `⌊k/d⌋` and `⌊k/d⌋+1` units. -/
theorem aLow_between (h : 0 < P.θ) :
    lowCut P.n P.m lam < aLow P lam ∧ aLow P lam < lowCut P.n (P.m + 1) lam := by
  have hk1 := hm1 P
  have hr := RMUA.aLow_spec P.hm P.hmn hlam
  -- `Θ` for `m+1` units is negative below its cutoff and positive above it
  have key : lowCut P.n (P.m + 1) lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      RMUA.aLow P.n P.m lam < lowCut P.n (P.m + 1) lam ∧
      RMUA.Theta P.n (P.m + 1) lam (RMUA.aLow P.n P.m lam) < 0 ∧
      RMUA.Theta P.n (P.m + 1) lam (lowCut P.n (P.m + 1) lam) = 0 := by
    unfold lowCut
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt P.hmn) with h1 | h1
    · have h1' : P.m + 1 = P.n := h1
      have he := exp_mem hlam
      have hlt := aLow_lt_exp P.hm P.hmn hlam
      rw [if_neg (by omega), h1', Theta_full (hn1 P) hr.1.1, Theta_full (hn1 P) he.1, Real.log_exp]
      refine ⟨he, hlt, ?_, by field_simp; ring⟩
      have h2 := Real.log_lt_log hr.1.1 hlt
      rw [Real.log_exp] at h2
      have h3 := mul_lt_mul_of_pos_left h2 hlam
      have h4 : lam * (-1 / lam) = -1 := by field_simp
      linarith
    · have h1' : P.m + 1 < P.n := h1
      have h2 := RMUA.aLow_spec hk1 h1' hlam
      have h3 := (prop3_k P.hm h1' hlam).1
      rw [if_pos h1']
      refine ⟨h2.1, h3, ?_, RMUA.Theta_aLow hk1 h1' hlam⟩
      have h5 := mul_lt_mul_of_pos_left ((RMUA.HV_strictAntiOn hk1 h1') hr.1 h2.1 h3) hlam
      rw [h2.2] at h5
      rw [RMUA.Theta_eq hk1 hr.1.1.le hr.1.2]
      exact mul_neg_of_pos_of_neg (RMUA.D_pos hk1 hr.1.1.le hr.1.2) (by linarith)
  obtain ⟨hs, hlt, h1, h2⟩ := key
  have e0 : lowCut P.n P.m lam = RMUA.aLow P.n P.m lam := by unfold lowCut; rw [if_pos P.hmn]
  rw [e0]
  constructor
  · have h3 : Theta P lam (RMUA.aLow P.n P.m lam) < 0 := by
      rw [Theta_avg]; simp only [avg]
      rw [RMUA.Theta_aLow P.hm P.hmn hlam, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg h h1
    by_contra h4
    rcases (not_lt.1 h4).lt_or_eq with h5 | h5
    · linarith [(Theta_pos_iff hlam hr.1).2 h5]
    · rw [← h5, Theta_aLow hlam] at h3; exact lt_irrefl _ h3
  · rw [← Theta_pos_iff hlam hs, Theta_avg]; simp only [avg]
    rw [h2, mul_zero, add_zero]
    exact mul_pos (one_sub_pos P) ((RMUA.Theta_pos_iff P.hm P.hmn hlam hs).2 hlt)

/-- Otherwise the upper cutoff exceeds the one for `⌊k/d⌋` units, and it is below the one for `⌊k/d⌋+1`
units if that number is below `n`. -/
theorem aHigh_between (h : 0 < P.θ) :
    highCut P.n P.m lam < aHigh P lam ∧
      (P.m + 1 < P.n → aHigh P lam < highCut P.n (P.m + 1) lam) := by
  have hk1 := hm1 P
  have hr := RMUA.aHigh_spec P.hm P.hmn hlam
  unfold highCut
  rw [if_pos P.hmn]
  have hpos : 0 < RMUA.Delta P.n (P.m + 1) lam (RMUA.aHigh P.n P.m lam) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt P.hmn) with h1 | h1
    · have h1' : P.m + 1 = P.n := h1
      have hJ : ∀ q, RMUA.J P.n P.n q = 0 := fun q => by
        have hn : (P.n : ℝ) ≠ 0 := (n_pos P).ne'
        unfold RMUA.J; rw [D_full (hn1 P), RMUA.L_eq le_rfl (hn1 P), A_full (hn1 P)]
        field_simp; ring
      rw [h1']
      unfold RMUA.Delta; rw [hJ, sub_zero]
      refine mul_pos hlam ?_
      have hL : RMUA.L P.n P.n (RMUA.aHigh P.n P.m lam) = 1 - RMUA.aHigh P.n P.m lam := by
        have := hJ (RMUA.aHigh P.n P.m lam)
        unfold RMUA.J at this; rw [D_full (hn1 P)] at this; linarith
      rw [I_full (hn1 P) hr.1.1, hL]
      linarith [Real.log_lt_sub_one_of_pos hr.1.1 hr.1.2.ne]
    · exact (RMUA.Delta_pos_iff hk1 h1 hlam hr.1).2 (prop3_k P.hm h1 hlam).2
  constructor
  · rw [← Delta_pos_iff hlam hr.1, Delta_avg]; simp only [avg]
    rw [RMUA.Delta_aHigh P.hm P.hmn hlam, mul_zero, zero_add]
    exact mul_pos h hpos
  · intro h1
    rw [if_pos h1]
    have hs := RMUA.aHigh_spec hk1 h1 hlam
    have hneg : RMUA.Delta P.n P.m lam (RMUA.aHigh P.n (P.m + 1) lam) < 0 := by
      have h5 := mul_lt_mul_of_pos_left
        ((RMUA.HP_strictAntiOn P.hm P.hmn) hr.1 hs.1 (prop3_k P.hm h1 hlam).2) hlam
      rw [hr.2] at h5
      rw [RMUA.Delta_eq P.hm P.hmn hs.1.1.le hs.1.2]
      exact mul_neg_of_pos_of_neg (RMUA.J_pos P.hm P.hmn hs.1.1.le hs.1.2) (by linarith)
    have h3 : Delta P lam (RMUA.aHigh P.n (P.m + 1) lam) < 0 := by
      rw [Delta_avg]; simp only [avg]
      rw [RMUA.Delta_aHigh hk1 h1 hlam, mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg (one_sub_pos P) hneg
    by_contra h4
    rcases (not_lt.1 h4).lt_or_eq with h5 | h5
    · linarith [(Delta_pos_iff hlam hs.1).2 h5]
    · rw [h5, Delta_aHigh (by rw [← h5]; exact hs.1.2)] at h3; exact lt_irrefl _ h3

end neighbors

end RMUA.Dem
