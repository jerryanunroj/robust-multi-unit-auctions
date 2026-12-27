import RobustMultiUnitAuctions.Threshold

/-!
# The two cutoffs, the three regimes and the choice of the atom (Section 4.1)
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a x c lam : ℝ}

open Classical in
/-- The cutoff `a̲` of (6): the solution of `λ H_V(a̲)=1` in `(0,1)`. -/
noncomputable def aLow (n k : ℕ) (lam : ℝ) : ℝ :=
  if h : ∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HV n k q = 1 then h.choose else 0

open Classical in
/-- The cutoff `a̅` of (6): the solution of `λ H_P(a̅)=1` in `(0,1)`. -/
noncomputable def aHigh (n k : ℕ) (lam : ℝ) : ℝ :=
  if h : ∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HP n k q = 1 then h.choose else 0

theorem eq_inv_iff_mul {l y : ℝ} (hl : 0 < l) : y = l⁻¹ ↔ l * y = 1 := by
  constructor
  · rintro rfl; exact mul_inv_cancel₀ hl.ne'
  · intro h; exact eq_inv_of_mul_eq_one_right h

section cut
variable (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam)
include hk hkn hlam

theorem existsUnique_aLow : ∃! q, q ∈ Set.Ioo (0 : ℝ) 1 ∧ lam * HV n k q = 1 := by
  have := existsUnique_of_antitone (continuousOn_HV hk hkn) (HV_strictAntiOn hk hkn)
    (tendsto_HV_zero hk) (tendsto_HV_one hk hkn) (inv_pos.2 hlam)
  simpa only [eq_inv_iff_mul hlam] using this

theorem existsUnique_aHigh : ∃! q, q ∈ Set.Ioo (0 : ℝ) 1 ∧ lam * HP n k q = 1 := by
  have := existsUnique_of_antitone (continuousOn_HP hk hkn) (HP_strictAntiOn hk hkn)
    (tendsto_HP_zero hk hkn) (tendsto_HP_one hk hkn) (inv_pos.2 hlam)
  simpa only [eq_inv_iff_mul hlam] using this

theorem aLow_spec : aLow n k lam ∈ Set.Ioo (0 : ℝ) 1 ∧ lam * HV n k (aLow n k lam) = 1 := by
  have h : ∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HV n k q = 1 := (existsUnique_aLow hk hkn hlam).exists
  unfold aLow; rw [dif_pos h]; exact h.choose_spec

theorem aHigh_spec : aHigh n k lam ∈ Set.Ioo (0 : ℝ) 1 ∧ lam * HP n k (aHigh n k lam) = 1 := by
  have h : ∃ q ∈ Set.Ioo (0 : ℝ) 1, lam * HP n k q = 1 := (existsUnique_aHigh hk hkn hlam).exists
  unfold aHigh; rw [dif_pos h]; exact h.choose_spec

theorem aLow_unique {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (h : lam * HV n k q = 1) :
    q = aLow n k lam := (existsUnique_aLow hk hkn hlam).unique ⟨hq, h⟩ (aLow_spec hk hkn hlam)

theorem aHigh_unique {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (h : lam * HP n k q = 1) :
    q = aHigh n k lam := (existsUnique_aHigh hk hkn hlam).unique ⟨hq, h⟩ (aHigh_spec hk hkn hlam)

omit hkn hlam in
theorem Theta_eq {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Theta n k lam q = D n k q * (1 - lam * HV n k q) := by
  have := (D_pos (n := n) hk h0 h1).ne'
  unfold Theta HV; field_simp

omit hlam in
theorem Delta_eq {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Delta n k lam q = J n k q * (lam * HP n k q - 1) := by
  have := (J_pos hk hkn h0 h1).ne'
  unfold Delta HP; field_simp

theorem Theta_aLow : Theta n k lam (aLow n k lam) = 0 := by
  have h := aLow_spec hk hkn hlam
  rw [Theta_eq hk h.1.1.le h.1.2, h.2]; ring

theorem Delta_aHigh : Delta n k lam (aHigh n k lam) = 0 := by
  have h := aHigh_spec hk hkn hlam
  rw [Delta_eq hk hkn h.1.1.le h.1.2, h.2]; ring

/-- The sign of `Θ` is that of `q-a̲`. -/
theorem Theta_pos_iff {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < Theta n k lam q ↔ aLow n k lam < q := by
  have h := aLow_spec hk hkn hlam
  have hD := D_pos (n := n) hk hq.1.le hq.2
  have := (HV_strictAntiOn hk hkn).lt_iff_gt hq h.1
  rw [Theta_eq hk hq.1.le hq.2, mul_pos_iff_of_pos_left hD, sub_pos, ← this, ← h.2,
    mul_lt_mul_iff_right₀ hlam]

/-- The sign of `Δ` is that of `a̅-q`. -/
theorem Delta_pos_iff {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Delta n k lam q ↔ q < aHigh n k lam := by
  have h := aHigh_spec hk hkn hlam
  have hJ := J_pos hk hkn hq.1.le hq.2
  have := (HP_strictAntiOn hk hkn).lt_iff_gt h.1 hq
  rw [Delta_eq hk hkn hq.1.le hq.2, mul_pos_iff_of_pos_left hJ, sub_pos, ← this, ← h.2,
    mul_lt_mul_iff_right₀ hlam]

/-- `0<a̲<a̅<1`. -/
theorem aLow_lt_aHigh : aLow n k lam < aHigh n k lam := by
  have h1 := aLow_spec hk hkn hlam
  have h2 := aHigh_spec hk hkn hlam
  rw [← Theta_pos_iff hk hkn hlam h2.1, Theta_eq hk h2.1.1.le h2.1.2]
  refine mul_pos (D_pos hk h2.1.1.le h2.1.2) ?_
  rw [sub_pos, ← h2.2]
  exact mul_lt_mul_of_pos_left (HV_lt_HP hk hkn h2.1.1 h2.1.2) hlam

end cut

/-! ### The table in Proposition A-1 -/

/-- The atom `x` in the table. -/
noncomputable def xOpt (n k : ℕ) (lam a : ℝ) : ℝ :=
  if a ≤ aLow n k lam then aLow n k lam else if a < aHigh n k lam then a else aHigh n k lam

/-- The lowest threshold `u` in the table. -/
noncomputable def uOpt (n k : ℕ) (lam a : ℝ) : ℝ := if a ≤ aLow n k lam then aLow n k lam else a

/-- The shift `c` in the table. -/
noncomputable def cOpt (n k : ℕ) (lam a : ℝ) : ℝ :=
  if a < aHigh n k lam then 0 else (a - aHigh n k lam) / (1 - aHigh n k lam)

/-- The value (A-6). -/
noncomputable def Vopt (n k : ℕ) (lam a : ℝ) : ℝ :=
  (lam - 1) * cOpt n k lam a * k +
    (1 - cOpt n k lam a) * (lam * W n k (xOpt n k lam a) - A n k (xOpt n k lam a))

section table
variable (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam)
include hk hkn hlam

theorem table_low (h : a ≤ aLow n k lam) :
    xOpt n k lam a = aLow n k lam ∧ uOpt n k lam a = aLow n k lam ∧ cOpt n k lam a = 0 := by
  have := aLow_lt_aHigh hk hkn hlam
  simp [xOpt, uOpt, cOpt, h, h.trans_lt this]

omit hk hkn hlam in
theorem table_mid (h : aLow n k lam < a) (h' : a < aHigh n k lam) :
    xOpt n k lam a = a ∧ uOpt n k lam a = a ∧ cOpt n k lam a = 0 := by
  simp [xOpt, uOpt, cOpt, not_le.2 h, h']

theorem table_high (h : aHigh n k lam ≤ a) :
    xOpt n k lam a = aHigh n k lam ∧ uOpt n k lam a = a ∧
      cOpt n k lam a = (a - aHigh n k lam) / (1 - aHigh n k lam) := by
  have h1 := (aLow_lt_aHigh hk hkn hlam).trans_le h
  simp [xOpt, uOpt, cOpt, not_le.2 h1, not_lt.2 h]

theorem erU_table : erU (xOpt n k lam a) (cOpt n k lam a) = uOpt n k lam a := by
  rcases le_or_gt a (aLow n k lam) with h | h
  · obtain ⟨h1, h2, h3⟩ := table_low hk hkn hlam h; rw [h1, h2, h3]; simp [erU]
  rcases lt_or_ge a (aHigh n k lam) with h' | h'
  · obtain ⟨h1, h2, h3⟩ := table_mid h h'; rw [h1, h2, h3]; simp [erU]
  · obtain ⟨h1, h2, h3⟩ := table_high hk hkn hlam h'; rw [h1, h2, h3]
    have : 1 - aHigh n k lam ≠ 0 := (sub_pos.2 (aHigh_spec hk hkn hlam).1.2).ne'
    unfold erU; field_simp; ring

theorem xOpt_mem (ha1 : a < 1) : xOpt n k lam a ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr := aLow_spec hk hkn hlam
  rcases le_or_gt a (aLow n k lam) with h | h
  · rw [(table_low hk hkn hlam h).1]; exact hr.1
  rcases lt_or_ge a (aHigh n k lam) with h' | h'
  · rw [(table_mid h h').1]; exact ⟨hr.1.1.trans h, ha1⟩
  · rw [(table_high hk hkn hlam h').1]; exact (aHigh_spec hk hkn hlam).1

theorem cOpt_nonneg : 0 ≤ cOpt n k lam a := by
  unfold cOpt; split_ifs with h
  · exact le_rfl
  · exact div_nonneg (by linarith [not_lt.1 h]) (sub_pos.2 (aHigh_spec hk hkn hlam).1.2).le

theorem cOpt_lt_one (ha1 : a < 1) : cOpt n k lam a < 1 := by
  unfold cOpt; split_ifs with h
  · exact one_pos
  · rw [div_lt_one (sub_pos.2 (aHigh_spec hk hkn hlam).1.2)]; linarith

omit hk hkn hlam in
theorem le_uOpt : a ≤ uOpt n k lam a := by unfold uOpt; split_ifs with h <;> simp [h]

/-- The slack conditions (A-7). -/
theorem slacks (ha1 : a < 1) :
    0 ≤ Theta n k lam (xOpt n k lam a) ∧ 0 ≤ Delta n k lam (xOpt n k lam a) ∧
    (Theta n k lam (xOpt n k lam a) = 0 ↔ a ≤ aLow n k lam) ∧
    (Delta n k lam (xOpt n k lam a) = 0 ↔ aHigh n k lam ≤ a) := by
  have hr := aLow_spec hk hkn hlam
  have hρ := aHigh_spec hk hkn hlam
  have hlt := aLow_lt_aHigh hk hkn hlam
  rcases le_or_gt a (aLow n k lam) with h | h
  · rw [(table_low hk hkn hlam h).1, Theta_aLow hk hkn hlam]
    have := (Delta_pos_iff hk hkn hlam hr.1).2 hlt
    exact ⟨le_rfl, this.le, by simp [h], by constructor <;> intro h1 <;> linarith⟩
  rcases lt_or_ge a (aHigh n k lam) with h' | h'
  · rw [(table_mid h h').1]
    have h0 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1.trans h, ha1⟩
    have h1 := (Theta_pos_iff hk hkn hlam h0).2 h
    have h2 := (Delta_pos_iff hk hkn hlam h0).2 h'
    exact ⟨h1.le, h2.le, by constructor <;> intro h3 <;> linarith,
      by constructor <;> intro h3 <;> linarith⟩
  · rw [(table_high hk hkn hlam h').1, Delta_aHigh hk hkn hlam]
    have := (Theta_pos_iff hk hkn hlam hρ.1).2 hlt
    exact ⟨this.le, le_rfl, by constructor <;> intro h1 <;> linarith, by simp [h']⟩

theorem thrHyp_opt (ha1 : a < 1) : ThrHyp n k lam a (xOpt n k lam a) (cOpt n k lam a) := by
  have hx := xOpt_mem (a := a) hk hkn hlam ha1
  obtain ⟨s1, s2, s3, s4⟩ := slacks (a := a) hk hkn hlam ha1
  refine ⟨hk, hkn, hlam, hx.1, hx.2, cOpt_lt_one hk hkn hlam ha1, ?_, s1, s2, fun h => ?_, fun h => ?_⟩
  · rw [erU_table hk hkn hlam]; exact le_uOpt
  · rw [s4]; by_contra h1
    exact h (by unfold cOpt; rw [if_pos (not_le.1 h1)])
  · rw [s3]; by_contra h1
    rw [erU_table hk hkn hlam] at h
    exact h (by unfold uOpt; rw [if_neg h1])

end table

/-! ### The lower bound as a function of the atom -/

/-- The lower bound `Ψ` of Section 4.1, with `c=(a-x)₊/(1-x)`. -/
noncomputable def Psi (n k : ℕ) (lam a x : ℝ) : ℝ := psi n k lam x (max (a - x) 0 / (1 - x))

theorem erU_floor (hx : 0 < x) (hx1 : x < 1) : erU x (max (a - x) 0 / (1 - x)) = max x a := by
  have : 1 - x ≠ 0 := (sub_pos.2 hx1).ne'
  unfold erU
  rcases le_total a x with h | h
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left h]; simp
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right h]; field_simp; ring

/-- The derivative of `Ψ` when the floor does not bind (Appendix A.2). -/
theorem hasDerivAt_Psi_low (hk : 1 ≤ k) (hkn : k < n) (hx : 0 < x) (hx1 : x < 1) (hxd : x < a) :
    HasDerivAt (Psi n k lam a) (n * (1 - a) * Delta n k lam x / (1 - x) ^ 2) x := by
  have h1x : 1 - x ≠ 0 := (sub_pos.2 hx1).ne'
  have e : Psi n k lam a =ᶠ[𝓝 x] fun x => (lam - 1) * k * ((a - x) / (1 - x)) +
      (1 - a) / (1 - x) * (lam * W n k x - A n k x) := by
    filter_upwards [Iio_mem_nhds hxd, Iio_mem_nhds hx1] with z hz hz1
    have : 1 - z ≠ 0 := (sub_pos.2 hz1).ne'
    unfold Psi psi
    rw [max_eq_left (sub_nonneg.2 (le_of_lt hz))]; field_simp; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ => a - x) (-1) x := (hasDerivAt_id x).const_sub a
  refine (((h2.div h1 h1x).const_mul ((lam - 1) * k)).add
    (((hasDerivAt_const x (1 - a)).div h1 h1x).mul
      (((hasDerivAt_W hx).const_mul lam).sub (hasDerivAt_A x)))).congr_deriv ?_
  have hL := n_mul_L (k := k) hkn.le (by omega) x
  have hA : A n k x = k - n * L n k x := by linarith
  simp only [Pi.sub_apply, Pi.div_apply]
  unfold Delta J W
  rw [hA]; field_simp; ring

/-- The derivative of `Ψ` when the floor binds (Appendix A.2). -/
theorem hasDerivAt_Psi_high (hx : 0 < x) (hxd : a < x) :
    HasDerivAt (Psi n k lam a) (-(n * Theta n k lam x)) x := by
  have e : Psi n k lam a =ᶠ[𝓝 x] fun x => lam * W n k x - A n k x := by
    filter_upwards [Ioi_mem_nhds hxd] with z hz
    unfold Psi psi
    rw [max_eq_right (sub_nonpos.2 (le_of_lt hz))]; simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  refine (((hasDerivAt_W hx).const_mul lam).sub (hasDerivAt_A x)).congr_deriv ?_
  unfold Theta; ring

theorem Psi_xOpt (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) :
    Psi n k lam a (xOpt n k lam a) = Vopt n k lam a := by
  have hlt := aLow_lt_aHigh hk hkn hlam
  have : max (a - xOpt n k lam a) 0 / (1 - xOpt n k lam a) = cOpt n k lam a := by
    rcases le_or_gt a (aLow n k lam) with h | h
    · obtain ⟨h1, -, h3⟩ := table_low hk hkn hlam h
      rw [h1, h3, max_eq_right (sub_nonpos.2 h), zero_div]
    rcases lt_or_ge a (aHigh n k lam) with h' | h'
    · obtain ⟨h1, -, h3⟩ := table_mid h h'; rw [h1, h3]; simp
    · obtain ⟨h1, -, h3⟩ := table_high hk hkn hlam h'
      rw [h1, h3, max_eq_left (sub_nonneg.2 h')]
  unfold Psi psi Vopt; rw [this]

end RMUA
