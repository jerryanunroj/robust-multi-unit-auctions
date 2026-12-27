import RobustMultiUnitAuctions.Table3
import RobustMultiUnitAuctions.ReserveStatics

/-!
# Rational enclosures of minimax regrets

For `λ=1`, each lemma encloses the regret of one class between two rational numbers, given rational points on both sides of the root that defines
it. The conditions compare rational numbers, and the kernel evaluates them exactly.
-/

namespace RMUA.RatEval
open Set Finset

variable {n k : ℕ} {a p₁ p₂ lo hi : ℚ}

/-- Without a reserve: `V_a=(1-a)nπ₀D(π₀)`. -/
theorem va_bounds (hk : 1 ≤ k) (hkn : k < n) (H : 0 < p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧ a < 1 ∧ h n k p₁ < 1 ∧ 1 < h n k p₂ ∧
    lo < (1 - a) * n * (p₁ * D n k p₂) ∧ (1 - a) * n * (p₂ * D n k p₁) < hi) :
    (p₁ : ℝ) < pZero n k 1 ∧ pZero n k 1 < p₂ ∧ (lo : ℝ) < Va n k 1 a ∧ Va n k 1 a < hi := by
  obtain ⟨h0, h12, h1, ha, g1, g2, b1, b2⟩ := H
  obtain ⟨hp, he⟩ := pZero_spec (n := n) hk hkn one_pos
  have r0 : (0 : ℝ) < p₁ := by exact_mod_cast h0
  have r12 : (p₁ : ℝ) < p₂ := by exact_mod_cast h12
  have r1 : (p₂ : ℝ) < 1 := by exact_mod_cast h1
  have rd : (a : ℝ) < 1 := by exact_mod_cast ha
  have g1' : RMUA.h n k (p₁ : ℝ) < 1 := by rw [← h_cast hk hkn]; exact_mod_cast g1
  have g2' : 1 < RMUA.h n k (p₂ : ℝ) := by rw [← h_cast hk hkn]; exact_mod_cast g2
  have hm := h_strictMonoOn (n := n) hk hkn
  have a1 : (p₁ : ℝ) < pZero n k 1 := (hm.lt_iff_lt ⟨r0.le, r12.trans r1⟩ ⟨hp.1.le, hp.2⟩).1 (by rw [he]; exact g1')
  have a2 : pZero n k 1 < p₂ := (hm.lt_iff_lt ⟨hp.1.le, hp.2⟩ ⟨(r0.trans r12).le, r1⟩).1 (by rw [he]; exact g2')
  have hD := (D_strictAntiOn (n := n) hk hkn).antitoneOn
  have d1 := hD ⟨r0.le, (r12.trans r1).le⟩ ⟨hp.1.le, hp.2.le⟩ a1.le
  have d2 := hD ⟨hp.1.le, hp.2.le⟩ ⟨(r0.trans r12).le, r1.le⟩ a2.le
  have d3 := D_nonneg (n := n) (k := k) (r0.trans r12).le r1.le
  have hV : Va n k 1 a = (1 - a) * n * (pZero n k 1 * RMUA.D n k (pZero n k 1)) := by
    unfold Va B; linear_combination (1 - (a : ℝ)) * A_sub_C (n := n) (k := k) (pZero n k 1)
  have hc : (0 : ℝ) ≤ (1 - a) * n := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have b1' : (lo : ℝ) < (1 - a) * n * (p₁ * RMUA.D n k (p₂ : ℝ)) := by
    rw [← D_cast hk hkn.le]; exact_mod_cast b1
  have b2' : (1 - a) * n * (p₂ * RMUA.D n k (p₁ : ℝ)) < (hi : ℝ) := by
    rw [← D_cast hk hkn.le]; exact_mod_cast b2
  refine ⟨a1, a2, b1'.trans_le ?_, lt_of_le_of_lt ?_ b2'⟩ <;> rw [hV] <;> refine mul_le_mul_of_nonneg_left ?_ hc
  · exact mul_le_mul a1.le d2 d3 hp.1.le
  · exact mul_le_mul a2.le d1 (d3.trans d2) (r0.trans r12).le

/-- A fixed reserve is no better: `V_f=nL(q_f)>V_a`. -/
theorem det_floor (hk : 1 ≤ k) (hkn : k < n) (ha : (0 : ℝ) ≤ a) (ha1 : (a : ℝ) < 1) (hV : Va n k 1 a < hi)
    (H : 0 < p₂ ∧ p₂ < 1 ∧ L n k p₂ < p₂ * D n k p₂ ∧ hi < n * L n k p₂) :
    value 1 (detReserve n k (a : ℝ) 1) = ((Va n k 1 a : ℝ) : EReal) := by
  obtain ⟨h0, h1, g, b⟩ := H
  obtain ⟨hq, he⟩ := qf_spec (n := n) hk hkn one_pos
  have hp := (pZero_spec (n := n) hk hkn one_pos).1
  have r0 : (0 : ℝ) < p₂ := by exact_mod_cast h0
  have r1 : (p₂ : ℝ) < 1 := by exact_mod_cast h1
  have hq1 := hq.2.trans hp.2
  have g' : RMUA.L n k (p₂ : ℝ) < p₂ * RMUA.D n k (p₂ : ℝ) := by
    rw [← D_cast hk hkn.le, ← L_cast (by omega) hkn.le]; exact_mod_cast g
  have b' : (hi : ℝ) < n * RMUA.L n k (p₂ : ℝ) := by
    rw [← L_cast (by omega) hkn.le]; exact_mod_cast b
  have a2 : qf n k 1 < p₂ := by
    refine ((zeta_strictMono (n := n) hk hkn).lt_iff_lt ⟨hq.1.le, hq1⟩ ⟨r0.le, r1⟩).1 ?_
    rw [he]; unfold zeta; rwa [one_lt_div (L_pos hk r0.le r1)]
  have hL := (L_strictAntiOn (n := n) hk).antitoneOn ⟨hq.1.le, hq1.le⟩ ⟨r0.le, r1.le⟩ a2.le
  have e := n_mul_L (n := n) (k := k) hkn.le (by omega) (qf n k 1)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [((theorem3 (n := n) (k := k) hk hkn one_pos).2.2.2.2.2 (a : ℝ) ha ha1).1, min_eq_right]
  unfold Vf; nlinarith

/-- The best random reserve. The points `p₁<π<p₂` enclose the root of (C-5). -/
theorem vr_bounds (hk : 1 ≤ k) (hkn : k < n) (m m' : ℕ) (H : 0 < a ∧ a < 1 ∧ 0 < p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
      IHi n k m' a < D n k a ∧ a * 2 ^ m' ≤ 1 ∧ 1 < h n k p₁ ∧
      a * g n k p₁ < p₁ ∧ a * g n k p₂ < p₂ ∧ a * g n k p₂ * 2 ^ m ≤ 1 ∧ a * g n k p₁ * 2 ^ m ≤ 1 ∧ p₂ * 2 ^ m' ≤ 1 ∧ 0 < g n k p₁ ∧ 0 < g n k p₂ ∧
      D n k (a * g n k p₁) < ILo n k m (a * g n k p₁) - IHi n k m' p₁ + D n k p₁ / h n k p₁ ∧
      IHi n k m (a * g n k p₂) - ILo n k m' p₂ + D n k p₂ / h n k p₂ < D n k (a * g n k p₂) ∧
      0 ≤ ILo n k m (a * g n k p₂) - IHi n k m' p₁ ∧
      lo < n * a * L n k p₂ + n * (a * g n k p₁ * (ILo n k m (a * g n k p₂) - IHi n k m' p₁)) ∧
      n * a * L n k p₁ + n * (a * g n k p₂ * (IHi n k m (a * g n k p₁) - ILo n k m' p₂)) < hi) :
    ∃ v : ℝ, value 1 (randReserve n k (a : ℝ) 1) = ((v : ℝ) : EReal) ∧ (lo : ℝ) < v ∧ v < hi := by
  obtain ⟨ha0, ha1, h0, h12, h1, gr, hmd, gh, y1, y2, hm2, hm1, hm3, gg1, gg2, c1, c2, c0, b1, b2⟩ := H
  have r0 : (0 : ℝ) < p₁ := by exact_mod_cast h0
  have r12 : (p₁ : ℝ) < p₂ := by exact_mod_cast h12
  have r1 : (p₂ : ℝ) < 1 := by exact_mod_cast h1
  have rd0 : (0 : ℝ) < a := by exact_mod_cast ha0
  have rd1 : (a : ℝ) < 1 := by exact_mod_cast ha1
  have hmm : p₁ * 2 ^ m' ≤ 1 := (mul_le_mul_of_nonneg_right h12.le (by positivity)).trans hm3
  obtain ⟨i1, i2⟩ := I_bounds hk hkn m (mul_pos ha0 gg1) hm1
  obtain ⟨i3, i4⟩ := I_bounds hk hkn m (mul_pos ha0 gg2) hm2
  obtain ⟨j1, j2⟩ := I_bounds hk hkn m' h0 hmm
  obtain ⟨j3, j4⟩ := I_bounds hk hkn m' (h0.trans h12) hm3
  obtain ⟨-, l2⟩ := I_bounds hk hkn m' ha0 hmd
  have e1 : ((a * g n k p₁ : ℚ) : ℝ) = a * gg n k (p₁ : ℝ) := by push_cast; rw [g_cast hk hkn]
  have e2 : ((a * g n k p₂ : ℚ) : ℝ) = a * gg n k (p₂ : ℝ) := by push_cast; rw [g_cast hk hkn]
  have gr' := (Rat.cast_lt (K := ℝ)).2 gr
  have gh' := (Rat.cast_lt (K := ℝ)).2 gh
  have y1' := (Rat.cast_lt (K := ℝ)).2 y1
  have y2' := (Rat.cast_lt (K := ℝ)).2 y2
  have c1' := (Rat.cast_lt (K := ℝ)).2 c1
  have c2' := (Rat.cast_lt (K := ℝ)).2 c2
  have c0' := (Rat.cast_le (K := ℝ)).2 c0
  have b1' := (Rat.cast_lt (K := ℝ)).2 b1
  have b2' := (Rat.cast_lt (K := ℝ)).2 b2
  rw [D_cast hk hkn.le] at gr'
  rw [Rat.cast_one, h_cast hk hkn] at gh'
  rw [e1] at y1' i1 i2
  rw [e2] at y2' i3 i4
  rw [Rat.cast_add, Rat.cast_sub, Rat.cast_div, D_cast hk hkn.le, D_cast hk hkn.le, h_cast hk hkn, e1] at c1'
  rw [Rat.cast_add, Rat.cast_sub, Rat.cast_div, D_cast hk hkn.le, D_cast hk hkn.le, h_cast hk hkn, e2] at c2'
  rw [Rat.cast_zero, Rat.cast_sub] at c0'
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, e1, Rat.cast_sub, L_cast (by omega) hkn.le, Rat.cast_natCast] at b1'
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, e2, Rat.cast_sub, L_cast (by omega) hkn.le, Rat.cast_natCast] at b2'
  have p1I : (p₁ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨r0, r12.trans r1⟩
  have p2I : (p₂ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨r0.trans r12, r1⟩
  have hH1 : 1 < Hcap n k (a * gg n k (p₁ : ℝ)) p₁ := by
    rw [Hcap_of_lt y1', Ncap, one_lt_div (D_pos hk (dgg_mem hk hkn rd0 rd1 r0 p1I.2.le).1.le (dgg_mem hk hkn rd0 rd1 r0 p1I.2.le).2)]
    linarith
  have hH2 : Hcap n k (a * gg n k (p₂ : ℝ)) p₂ < 1 := by
    rw [Hcap_of_lt y2', Ncap, div_lt_one (D_pos hk (dgg_mem hk hkn rd0 rd1 p2I.1 r1.le).1.le (dgg_mem hk hkn rd0 rd1 p2I.1 r1.le).2)]
    linarith
  obtain ⟨hp, he⟩ := pZero_spec (n := n) hk hkn one_pos
  have hp0 : pZero n k 1 < p₁ := ((h_strictMonoOn (n := n) hk hkn).lt_iff_lt ⟨hp.1.le, hp.2⟩ ⟨r0.le, p1I.2⟩).1 (by rw [he]; exact gh')
  have hr : aLow n k 1 < a := by
    have hs := aLow_spec (n := n) hk hkn one_pos
    refine ((HV_strictAntiOn (n := n) hk hkn).lt_iff_gt ⟨rd0, rd1⟩ hs.1).1 ?_
    have := hs.2; rw [one_mul] at this
    rw [this]; unfold HV; rw [div_lt_one (D_pos hk rd0.le rd1)]; linarith
  have hz : (a : ℝ) < aZero n k 1 := by
    by_contra hc
    have := no_root_high (n := n) hk hkn one_pos rd1 (not_lt.1 hc) ⟨hp0, p1I.2⟩
    linarith
  have ha : (a : ℝ) ∈ Set.Ioo (aLow n k 1) (aZero n k 1) := ⟨hr, hz⟩
  obtain ⟨q1, q2⟩ := pR_mid hk hkn one_pos ha
  rw [one_mul] at q2
  have a1 : (p₁ : ℝ) < pR n k 1 a := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with h' | h'
    · rw [h'] at q2; linarith
    · have := mid_strictAnti hk hkn rd0 rd1 (hp.1.trans q1.1) h' p1I.2.le; linarith
  have a2 : pR n k 1 a < p₂ := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with h' | h'
    · rw [← h'] at q2; linarith
    · have := mid_strictAnti hk hkn rd0 rd1 p2I.1 h' q1.2.le; linarith
  refine ⟨_, (theorem4 (n := n) hk hkn one_pos rd0.le rd1).2.2, ?_⟩
  rw [VR_eq hk hkn one_pos rd0.le rd1, sR_mid ha]
  set p := pR n k 1 a
  have hpp : 0 < p := hp.1.trans q1.1
  have e : p * (a * gg n k p / p) = a * gg n k p := by field_simp
  rw [e]
  have hgm := (gg_strictMonoOn (n := n) hk hkn).monotoneOn
  have hy := dgg_mem (n := n) hk hkn rd0 rd1 hpp q1.2.le
  have hy1 := dgg_mem (n := n) hk hkn rd0 rd1 r0 p1I.2.le
  have hy2 := dgg_mem (n := n) hk hkn rd0 rd1 p2I.1 r1.le
  have m1 : a * gg n k (p₁ : ℝ) ≤ a * gg n k p :=
    mul_le_mul_of_nonneg_left (hgm ⟨r0.le, p1I.2.le⟩ ⟨hpp.le, q1.2.le⟩ a1.le) rd0.le
  have m2 : a * gg n k p ≤ a * gg n k (p₂ : ℝ) :=
    mul_le_mul_of_nonneg_left (hgm ⟨hpp.le, q1.2.le⟩ ⟨p2I.1.le, r1.le⟩ a2.le) rd0.le
  have hI := (I_strictAntiOn (n := n) hk).antitoneOn
  have hL := (L_strictAntiOn (n := n) hk).antitoneOn
  have k1 := hI ⟨hy1.1, hy1.2.le⟩ ⟨hy.1, hy.2.le⟩ m1
  have k2 := hI ⟨hy.1, hy.2.le⟩ ⟨hy2.1, hy2.2.le⟩ m2
  have k3 := hI ⟨r0, p1I.2.le⟩ ⟨hpp, q1.2.le⟩ a1.le
  have k4 := hI ⟨hpp, q1.2.le⟩ ⟨p2I.1, r1.le⟩ a2.le
  have k5 := hL ⟨r0.le, p1I.2.le⟩ ⟨hpp.le, q1.2.le⟩ a1.le
  have k6 := hL ⟨hpp.le, q1.2.le⟩ ⟨p2I.1.le, r1.le⟩ a2.le
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have eV : 1 * Wd n k a (a * gg n k p) p - RMUA.A n k (a * gg n k p) - n * RMUA.D n k p * (a * gg n k p - a * gg n k p) =
      n * a * RMUA.L n k p + n * (a * gg n k p * (I n k (a * gg n k p) - I n k p)) := by unfold Wd; ring
  rw [eV]
  have hnd := mul_pos hn rd0
  constructor
  · refine b1'.trans_le (add_le_add (mul_le_mul_of_nonneg_left k6 hnd.le) (mul_le_mul_of_nonneg_left ?_ hn.le))
    exact mul_le_mul m1 (by linarith) c0' hy.1.le
  · refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left k5 hnd.le) (mul_le_mul_of_nonneg_left ?_ hn.le)) b2'
    exact mul_le_mul m2 (by linarith) (by linarith) hy2.1.le

/-- The optimal mechanism for `a≥a̅`, with `p₁<a̅<p₂`: `V=(1-a)/(1-a̅)·n a̅ I(a̅)`. -/
theorem vopt_bounds (hk : 1 ≤ k) (hkn : k < n) (m : ℕ) (H : 0 < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ a ∧ a < 1 ∧ p₂ * 2 ^ m ≤ 1 ∧
      J n k p₁ < ILo n k m p₁ - L n k p₁ ∧ IHi n k m p₂ - L n k p₂ < J n k p₂ ∧ 0 ≤ ILo n k m p₂ ∧
      lo * (1 - p₁) < (1 - a) * (n * (p₁ * ILo n k m p₂)) ∧ (1 - a) * (n * (p₂ * IHi n k m p₁)) < hi * (1 - p₂) ∧ 0 ≤ lo ∧ 0 ≤ hi) :
    ∃ v : ℝ, value 1 (univ : Set (Mechanism n k (a : ℝ) 1)) = ((v : ℝ) : EReal) ∧ (lo : ℝ) < v ∧ v < hi := by
  obtain ⟨h0, h12, h2d, ha1, hm, c1, c2, c0, b1, b2, l0, u0⟩ := H
  have r0 : (0 : ℝ) < p₁ := by exact_mod_cast h0
  have r12 : (p₁ : ℝ) < p₂ := by exact_mod_cast h12
  have r2d : (p₂ : ℝ) ≤ a := by exact_mod_cast h2d
  have rd1 : (a : ℝ) < 1 := by exact_mod_cast ha1
  have r1 := r2d.trans_lt rd1
  have hmm : p₁ * 2 ^ m ≤ 1 := (mul_le_mul_of_nonneg_right h12.le (by positivity)).trans hm
  obtain ⟨i1, i2⟩ := I_bounds hk hkn m h0 hmm
  obtain ⟨i3, i4⟩ := I_bounds hk hkn m (h0.trans h12) hm
  have c1' := (Rat.cast_lt (K := ℝ)).2 c1
  have c2' := (Rat.cast_lt (K := ℝ)).2 c2
  have c0' : (0 : ℝ) ≤ ILo n k m p₂ := by exact_mod_cast c0
  have b1' := (Rat.cast_lt (K := ℝ)).2 b1
  have b2' := (Rat.cast_lt (K := ℝ)).2 b2
  have l0' : (0 : ℝ) ≤ lo := by exact_mod_cast l0
  have u0' : (0 : ℝ) ≤ hi := by exact_mod_cast u0
  rw [Rat.cast_sub, J_cast hk hkn, L_cast (by omega) hkn.le] at c1' c2'
  push_cast at b1' b2'
  obtain ⟨hρ, he⟩ := aHigh_spec (n := n) hk hkn one_pos
  rw [one_mul] at he
  have hH := HP_strictAntiOn (n := n) hk hkn
  have a1 : (p₁ : ℝ) < aHigh n k 1 := by
    refine (hH.lt_iff_gt hρ ⟨r0, r12.trans r1⟩).1 ?_
    rw [he]; unfold HP; rw [one_lt_div (J_pos hk hkn r0.le (r12.trans r1))]; linarith
  have a2 : aHigh n k 1 < p₂ := by
    refine (hH.lt_iff_gt ⟨r0.trans r12, r1⟩ hρ).1 ?_
    rw [he]; unfold HP; rw [div_lt_one (J_pos hk hkn (r0.trans r12).le r1)]; linarith
  obtain ⟨S, hS⟩ := exists_formatRule (n := n) (k := k) (lam := 1) (a := a) hk hkn one_pos rd1
  refine ⟨_, (theorem1 hk hkn one_pos ((r0.trans r12).le.trans r2d) rd1 hS).2.2.2.2.2.1, ?_⟩
  obtain ⟨e1, -, e3⟩ := table_high (n := n) (k := k) (lam := 1) (a := a) hk hkn one_pos (a2.le.trans r2d)
  have hI := (I_strictAntiOn (n := n) hk).antitoneOn
  have k1 := hI ⟨r0, (r12.trans r1).le⟩ ⟨hρ.1, hρ.2.le⟩ a1.le
  have k2 := hI ⟨hρ.1, hρ.2.le⟩ ⟨r0.trans r12, r1.le⟩ a2.le
  have h1ρ := sub_pos.2 hρ.2
  have eV : Vopt n k 1 a = (1 - a) * (n * (aHigh n k 1 * I n k (aHigh n k 1))) / (1 - aHigh n k 1) := by
    unfold Vopt W; rw [e1, e3]; field_simp; ring
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1d := sub_pos.2 rd1
  rw [eV]
  constructor
  · rw [lt_div_iff₀ h1ρ]
    refine (mul_le_mul_of_nonneg_left (by linarith) l0').trans_lt (b1'.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hn.le) h1d.le))
    exact mul_le_mul a1.le (i3.trans k2) c0' hρ.1.le
  · rw [div_lt_iff₀ h1ρ]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hn.le) h1d.le) (b2'.trans_le (mul_le_mul_of_nonneg_left (by linarith) u0'))
    exact mul_le_mul a2.le (k1.trans i2) (I_nonneg hρ.1.le hρ.2.le) (r0.trans r12).le

end RMUA.RatEval

namespace RMUA
open RatEval Set

namespace RatEval

theorem rand_half_2 : (((707493/1000000 : ℚ) : ℝ) : EReal) < ratio (randReserve 2 1 ((1/2 : ℚ) : ℝ) 1) ∧
    ratio (randReserve 2 1 ((1/2 : ℚ) : ℝ) 1) < (((707510/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨rand_lower (p := 41778/100000) (by norm_num) (by norm_num) 1 1 (by decide +kernel),
    rand_upper (p := 417784/1000000) (by norm_num) (by norm_num) 1 1 (by decide +kernel)⟩

theorem rand_half_64 : (((605250/1000000 : ℚ) : ℝ) : EReal) < ratio (randReserve 64 32 ((1/2 : ℚ) : ℝ) 1) ∧
    ratio (randReserve 64 32 ((1/2 : ℚ) : ℝ) 1) < (((605280/1000000 : ℚ) : ℝ) : EReal) :=
  ⟨rand_lower (p := 401298/1000000) (by norm_num) (by norm_num) 1 1 (by decide +kernel),
    rand_upper (p := 401299/1000000) (by norm_num) (by norm_num) 1 1 (by decide +kernel)⟩

end RatEval

private theorem e2 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by push_cast; ring

/-- **Four units and eight buyers under regret (end of Section 5.2)**, at `a=0.5` and `λ=1`. The regret is `1.138` without a reserve and with the best
fixed reserve, `1.116` with the best random reserve and `0.867` with the optimal auction. -/
theorem eight_four_regret :
    (∃ v : ℝ, value 1 (noReserve 8 4 (1 / 2) 1) = ((v : ℝ) : EReal) ∧ value 1 (detReserve 8 4 (1 / 2) 1) = ((v : ℝ) : EReal) ∧ |v - 1.138| < 0.0005) ∧
    (∃ v : ℝ, value 1 (randReserve 8 4 (1 / 2) 1) = ((v : ℝ) : EReal) ∧ |v - 1.116| < 0.0005) ∧
    (∃ v : ℝ, value 1 (univ : Set (Mechanism 8 4 (1 / 2) 1)) = ((v : ℝ) : EReal) ∧ |v - 0.867| < 0.0005) := by
  have hk : 1 ≤ 4 := by norm_num
  have hkn : 4 < 8 := by norm_num
  obtain ⟨-, -, a1, a2⟩ := va_bounds (n := 8) (k := 4) (a := 1 / 2) (p₁ := 388994 / 1000000) (p₂ := 388996 / 1000000) (lo := 11377 / 10000)
    (hi := 11378 / 10000) hk hkn (by decide +kernel)
  have a3 := det_floor (n := 8) (k := 4) (a := 1 / 2) (p₂ := 264 / 1000) hk hkn (by norm_num) (by norm_num) a2 (by decide +kernel)
  obtain ⟨v, b0, b1, b2⟩ := vr_bounds (n := 8) (k := 4) (a := 1 / 2) (p₁ := 404452 / 1000000) (p₂ := 404454 / 1000000) (lo := 11161 / 10000)
    (hi := 11162 / 10000) hk hkn 1 1 (by decide +kernel)
  obtain ⟨w, c0, c1, c2⟩ := vopt_bounds (n := 8) (k := 4) (a := 1 / 2) (p₁ := 228722 / 1000000) (p₂ := 228723 / 1000000) (lo := 8667 / 10000)
    (hi := 8669 / 10000) hk hkn 2 (by decide +kernel)
  rw [e2] at a1 a2 a3 b0 c0
  push_cast at a1 a2 b1 b2 c1 c2
  refine ⟨⟨_, noReserve_value hk hkn one_pos (by norm_num) (by norm_num), a3, ?_⟩, ⟨v, b0, ?_⟩, ⟨w, c0, ?_⟩⟩ <;> rw [abs_lt] <;>
    constructor <;> linarith

private theorem real_of' {r : EReal} {l u : ℚ} (h : ((l : ℝ) : EReal) < r ∧ r < ((u : ℝ) : EReal)) : ∃ v : ℝ, r = (v : EReal) ∧ (l : ℝ) < v ∧ v < u := by
  have hr : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal (h.2.trans (EReal.coe_lt_top _)).ne (lt_trans (EReal.bot_lt_coe _) h.1).ne'
  refine ⟨r.toReal, hr.symm, ?_, ?_⟩ <;> rw [← EReal.coe_lt_coe_iff, hr]
  exacts [h.1, h.2]

private theorem half_gain {m : ℕ} {g : ℝ} {l1 u1 l3 u3 : ℚ}
    (h1 : ((l1 : ℝ) : EReal) < ratio (randReserve (2 * m) m ((1/2 : ℚ) : ℝ) 1) ∧ ratio (randReserve (2 * m) m ((1/2 : ℚ) : ℝ) 1) < ((u1 : ℝ) : EReal))
    (h3 : ((l3 : ℝ) : EReal) < ratio (univ : Set (Mechanism (2 * m) m ((1/2 : ℚ) : ℝ) 1)) ∧
      ratio (univ : Set (Mechanism (2 * m) m ((1/2 : ℚ) : ℝ) 1)) < ((u3 : ℝ) : EReal))
    (H : -0.05 < 100 * ((l3 : ℝ) - u1) - g ∧ 100 * ((u3 : ℝ) - l1) - g < 0.05) :
    ∃ v₁ v₃ : ℝ, ratio (randReserve (2 * m) m (1 / 2) 1) = (v₁ : EReal) ∧ ratio (univ : Set (Mechanism (2 * m) m (1 / 2) 1)) = (v₃ : EReal) ∧
      |100 * (v₃ - v₁) - g| < 0.05 := by
  rw [e2] at h1 h3
  obtain ⟨v1, e1, a1, b1⟩ := real_of' h1
  obtain ⟨v3, e3, a3, b3⟩ := real_of' h3
  refine ⟨v1, v3, e1, e3, ?_⟩
  rw [abs_lt]; constructor <;> linarith [H.1, H.2]

/-- **The advantage of the lottery as the market grows (after Proposition 7).** With `k=n/2` and `a/b=0.5`, the optimal mechanism guarantees `3.9`
percentage points more than the best random reserve with two buyers, `7.7` more with eight and `12.7` more with `64`. -/
theorem lottery_gain_half :
    (∃ v₁ v₃ : ℝ, ratio (randReserve (2 * 1) 1 (1 / 2) 1) = (v₁ : EReal) ∧ ratio (univ : Set (Mechanism (2 * 1) 1 (1 / 2) 1)) = (v₃ : EReal) ∧
      |100 * (v₃ - v₁) - 3.9| < 0.05) ∧
    (∃ v₁ v₃ : ℝ, ratio (randReserve (2 * 4) 4 (1 / 2) 1) = (v₁ : EReal) ∧ ratio (univ : Set (Mechanism (2 * 4) 4 (1 / 2) 1)) = (v₃ : EReal) ∧
      |100 * (v₃ - v₁) - 7.7| < 0.05) ∧
    (∃ v₁ v₃ : ℝ, ratio (randReserve (2 * 32) 32 (1 / 2) 1) = (v₁ : EReal) ∧ ratio (univ : Set (Mechanism (2 * 32) 32 (1 / 2) 1)) = (v₃ : EReal) ∧
      |100 * (v₃ - v₁) - 12.7| < 0.05) :=
  ⟨half_gain (m := 1) rand_half_2 half_2 (by norm_num), half_gain (m := 4) rand_5_4 opt_5_4 (by norm_num),
    half_gain (m := 32) rand_half_64 half_64 (by norm_num)⟩

/-- **One unit and two buyers under regret (Appendix F)**, at `a=1/2` and `λ=1`: `a₀=2/3`, `V_a=1/4`, and the best random reserve has the
worst-case regret `0.247`. -/
theorem two_one_regret : aZero 2 1 1 = 2 / 3 ∧ Va 2 1 1 (1 / 2) = 1 / 4 ∧
    ∃ v : ℝ, value 1 (randReserve 2 1 (1 / 2) 1) = ((v : ℝ) : EReal) ∧ |v - 0.247| < 0.0005 := by
  have hk : 1 ≤ 1 := le_rfl
  have hkn : 1 < 2 := by norm_num
  obtain ⟨v, b0, b1, b2⟩ := vr_bounds (n := 2) (k := 1) (a := 1 / 2) (p₁ := 518318 / 1000000) (p₂ := 518319 / 1000000) (lo := 2471 / 10000)
    (hi := 2472 / 10000) hk hkn 1 0 (by decide +kernel)
  rw [e2] at b0
  push_cast at b1 b2
  have hp : pZero 2 1 1 = 1 / 2 := by
    obtain ⟨h1, h2⟩ := pZero_spec (n := 2) (k := 1) hk hkn one_pos
    have h3 : 1 - pZero 2 1 1 ≠ 0 := (sub_pos.2 h1.2).ne'
    unfold h at h2; rw [D_k1 hkn] at h2; unfold binP at h2; norm_num at h2
    rw [div_eq_one_iff_eq h3] at h2; linarith
  refine ⟨?_, ?_, v, b0, by rw [abs_lt]; constructor <;> linarith⟩
  · rw [aZero_k1 le_rfl one_pos]; norm_num
  · unfold Va B; rw [hp]
    have := A_sub_C (n := 2) (k := 1) (1 / 2)
    rw [D_k1 hkn] at this; norm_num at this ⊢; linarith

end RMUA
