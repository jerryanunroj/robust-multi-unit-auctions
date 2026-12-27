import RobustMultiUnitAuctions.DemandRatio

/-!
# The primitives when buyers want several units (Appendix A.3)

Quantities are measured in multiples of the demand limit. `P : Par` stores the number of buyers `n`,
the number `m = ⌊k/d⌋` of buyers who can be served fully, and the share `θ = k/d - m ∈ [0,1)` of the
demand of one more buyer. Every function is the average, with weights `1-θ` and `θ`, of its versions
for `m` and `m+1` units under unit demand. The case `θ=0` is included.
-/

namespace RMUA.Dem
open Finset MeasureTheory Set Filter Topology

/-- Buyers, fully served buyers and the share left for one more buyer. -/
structure Par where
  n : ℕ
  m : ℕ
  θ : ℝ
  hm : 1 ≤ m
  hmn : m < n
  h0 : 0 ≤ θ
  h1 : θ < 1

/-- The supply `κ = k/d` per unit of demand. -/
def Par.κ (P : Par) : ℝ := P.m + P.θ

/-- The average of the versions for `m` and `m+1` units. -/
def avg (P : Par) (f : ℕ → ℝ) : ℝ := (1 - P.θ) * f P.m + P.θ * f (P.m + 1)

noncomputable def A (P : Par) (q : ℝ) : ℝ := avg P fun k => RMUA.A P.n k q
noncomputable def D (P : Par) (q : ℝ) : ℝ := avg P fun k => RMUA.D P.n k q
noncomputable def C (P : Par) (q : ℝ) : ℝ := avg P fun k => RMUA.C P.n k q
noncomputable def L (P : Par) (q : ℝ) : ℝ := avg P fun k => RMUA.L P.n k q
noncomputable def I (P : Par) (q : ℝ) : ℝ := avg P fun k => RMUA.I P.n k q
noncomputable def J (P : Par) (q : ℝ) : ℝ := avg P fun k => RMUA.J P.n k q
noncomputable def W (P : Par) (q : ℝ) : ℝ := avg P fun k => RMUA.W P.n k q
noncomputable def AP (P : Par) (q : ℝ) : ℝ := avg P fun k => RMUA.AP P.n k q
/-- `-D'`. -/
noncomputable def dD (P : Par) (q : ℝ) : ℝ := avg P fun k => RMUA.dD P.n k q
noncomputable def HV (P : Par) (q : ℝ) : ℝ := I P q / D P q
noncomputable def HP (P : Par) (q : ℝ) : ℝ := (I P q - L P q) / J P q
/-- `h = -qD'/D`. -/
noncomputable def h (P : Par) (q : ℝ) : ℝ := q * dD P q / D P q
noncomputable def gam (P : Par) (q : ℝ) : ℝ := J P q / ((1 - q) * D P q)
noncomputable def Theta (P : Par) (lam q : ℝ) : ℝ := D P q - lam * I P q
noncomputable def Delta (P : Par) (lam q : ℝ) : ℝ := lam * (I P q - L P q) - J P q
noncomputable def Gam (P : Par) (q : ℝ) : ℝ := J P q * (HP P q - HV P q)

variable (P : Par)

theorem one_sub_pos : 0 < 1 - P.θ := sub_pos.2 P.h1
theorem hm1 : 1 ≤ P.m + 1 := by omega
theorem hn1 : 1 ≤ P.n := by have := P.hmn; omega
theorem n_pos : (0 : ℝ) < P.n := by exact_mod_cast hn1 P

theorem κ_pos : 0 < P.κ := by
  have : (1 : ℝ) ≤ P.m := by exact_mod_cast P.hm
  have := P.h0; unfold Par.κ; linarith

theorem κ_lt : P.κ < P.n := by
  have : (P.m : ℝ) + 1 ≤ P.n := by exact_mod_cast P.hmn
  have := P.h1; unfold Par.κ; linarith

theorem hasDerivAt_avg {f f' : ℕ → ℝ → ℝ} {q : ℝ} (hd : ∀ k, 1 ≤ k → HasDerivAt (f k) (f' k q) q) :
    HasDerivAt (fun q => avg P fun k => f k q) (avg P fun k => f' k q) q :=
  ((hd _ P.hm).const_mul _).add ((hd _ (hm1 P)).const_mul _)

theorem avg_mono {f g : ℕ → ℝ} (hf : ∀ k, 1 ≤ k → k ≤ P.n → f k ≤ g k) : avg P f ≤ avg P g :=
  add_le_add (mul_le_mul_of_nonneg_left (hf _ P.hm P.hmn.le) (one_sub_pos P).le)
    (mul_le_mul_of_nonneg_left (hf _ (hm1 P) P.hmn) P.h0)

theorem avg_lt {f g : ℕ → ℝ} (hf : ∀ k, 1 ≤ k → k ≤ P.n → f k ≤ g k) (h1 : f P.m < g P.m) :
    avg P f < avg P g :=
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 (one_sub_pos P))
    (mul_le_mul_of_nonneg_left (hf _ (hm1 P) P.hmn) P.h0)

theorem avg_const (c : ℝ) : avg P (fun _ => c) = c := by unfold avg; ring
theorem avg_cast : avg P (fun k => (k : ℝ)) = P.κ := by unfold avg Par.κ; push_cast; ring

/-! ### Linear identities and signs -/

theorem continuous_A : Continuous (A P) :=
  (RMUA.continuous_A.const_mul _).add (RMUA.continuous_A.const_mul _)
theorem continuous_D : Continuous (D P) :=
  (RMUA.continuous_D.const_mul _).add (RMUA.continuous_D.const_mul _)
theorem continuous_C : Continuous (C P) :=
  (RMUA.continuous_C.const_mul _).add (RMUA.continuous_C.const_mul _)
theorem continuous_AP : Continuous (AP P) :=
  (RMUA.continuous_AP.const_mul _).add (RMUA.continuous_AP.const_mul _)
theorem continuous_dD : Continuous (dD P) :=
  (RMUA.continuous_dD.const_mul _).add (RMUA.continuous_dD.const_mul _)
theorem continuous_L : Continuous (L P) :=
  (RMUA.continuous_L.const_mul _).add (RMUA.continuous_L.const_mul _)
theorem continuous_J : Continuous (J P) :=
  ((RMUA.continuous_J P.hm).const_mul _).add ((RMUA.continuous_J (hm1 P)).const_mul _)

theorem hasDerivAt_A (q : ℝ) : HasDerivAt (A P) (P.n * D P q) q :=
  (hasDerivAt_avg P (f' := fun k q => P.n * RMUA.D P.n k q) fun k _ => RMUA.hasDerivAt_A q).congr_deriv
    (by unfold D avg; ring)

theorem hasDerivAt_D (q : ℝ) : HasDerivAt (D P) (-dD P q) q :=
  (hasDerivAt_avg P (f' := fun k q => -RMUA.dD P.n k q) fun _ hk => RMUA.hasDerivAt_D hk q).congr_deriv
    (by unfold dD avg; ring)

theorem hasDerivAt_L (q : ℝ) : HasDerivAt (L P) (-D P q) q :=
  (hasDerivAt_avg P (f' := fun k q => -RMUA.D P.n k q) fun _ _ => RMUA.hasDerivAt_L q).congr_deriv
    (by unfold D avg; ring)

theorem hasDerivAt_I {q : ℝ} (hq : 0 < q) : HasDerivAt (I P) (-(D P q / q)) q :=
  (hasDerivAt_avg P (f' := fun k q => -(RMUA.D P.n k q / q))
    fun _ _ => RMUA.hasDerivAt_I hq).congr_deriv (by unfold D avg; ring)

theorem hasDerivAt_J (q : ℝ) : HasDerivAt (J P) (-((1 - q) * dD P q)) q :=
  (hasDerivAt_avg P (f' := fun k q => -((1 - q) * RMUA.dD P.n k q))
    fun _ hk => RMUA.hasDerivAt_J hk q).congr_deriv (by unfold dD avg; ring)

theorem hasDerivAt_W {q : ℝ} (hq : 0 < q) : HasDerivAt (W P) (P.n * I P q) q :=
  (hasDerivAt_avg P (f' := fun k q => P.n * RMUA.I P.n k q) fun _ _ => RMUA.hasDerivAt_W hq).congr_deriv
    (by unfold I avg; ring)

theorem q_mul_dD' {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn : 2 ≤ n) (q : ℝ) :
    q * RMUA.dD n k q = k * binP (n - 1) k q := by
  rcases hkn.lt_or_eq with h1 | rfl
  · exact RMUA.q_mul_dD hk h1 q
  · unfold RMUA.dD binP
    rw [Nat.choose_eq_zero_of_lt (show k - 1 - 1 < k - 1 by omega),
      Nat.choose_eq_zero_of_lt (show k - 1 < k by omega)]; simp

theorem two_le_n : 2 ≤ P.n := by have := P.hmn; have := P.hm; omega

theorem hasDerivAt_C (q : ℝ) : HasDerivAt (C P) (P.n * (q * dD P q)) q := by
  refine (hasDerivAt_avg P (f' := fun k q => P.n * (k * binP (P.n - 1) k q))
    fun _ _ => RMUA.hasDerivAt_C q).congr_deriv ?_
  have h1 := q_mul_dD' P.hm P.hmn.le (two_le_n P) q
  have h2 := q_mul_dD' (hm1 P) P.hmn (two_le_n P) q
  unfold dD avg; simp only [← h1, ← h2]; ring

theorem A_sub_C (q : ℝ) : A P q - C P q = P.n * q * D P q := by
  have h1 := RMUA.A_sub_C (n := P.n) (k := P.m) q
  have h2 := RMUA.A_sub_C (n := P.n) (k := P.m + 1) q
  unfold A C D avg; linear_combination (1 - P.θ) * h1 + P.θ * h2

theorem n_mul_L (q : ℝ) : P.n * L P q = P.κ - A P q := by
  have h1 := RMUA.n_mul_L P.hmn.le (hn1 P) q
  have h2 := RMUA.n_mul_L (k := P.m + 1) P.hmn (hn1 P) q
  push_cast at h2
  unfold L A avg Par.κ; linear_combination (1 - P.θ) * h1 + P.θ * h2

theorem J_eq (q : ℝ) : J P q = (1 - q) * D P q - L P q := by
  unfold J D L avg RMUA.J; ring

theorem W_eq (x : ℝ) : W P x = A P x + P.n * x * I P x := by
  unfold W A I avg RMUA.W; ring

theorem one_sub_mul_AP (q : ℝ) : (1 - q) * AP P q = A P q - P.κ * q := by
  have h1 := RMUA.one_sub_mul_AP P.hmn.le q
  have h2 := RMUA.one_sub_mul_AP (k := P.m + 1) P.hmn q
  push_cast at h2
  unfold AP A avg Par.κ; linear_combination (1 - P.θ) * h1 + P.θ * h2

theorem A_one : A P 1 = P.κ := by
  unfold A; rw [avg, RMUA.A_one P.hmn.le, RMUA.A_one P.hmn]; unfold Par.κ; push_cast; ring
theorem A_zero : A P 0 = 0 := by unfold A avg; simp [RMUA.A_zero]
theorem L_one : L P 1 = 0 := by unfold L avg; simp [RMUA.L_one]
theorem I_one : I P 1 = 0 := by unfold I avg; simp [RMUA.I_one]
theorem J_one : J P 1 = 0 := by unfold J avg; simp [RMUA.J_one]
theorem D_zero : D P 0 = 1 := by
  unfold D avg; simp only [RMUA.D_zero P.hm, RMUA.D_zero (hm1 P)]; ring

theorem D_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < D P q :=
  add_pos_of_pos_of_nonneg (mul_pos (one_sub_pos P) (RMUA.D_pos P.hm h0 h1))
    (mul_nonneg P.h0 (RMUA.D_nonneg h0 h1.le))
theorem D_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ D P q :=
  add_nonneg (mul_nonneg (one_sub_pos P).le (RMUA.D_nonneg h0 h1))
    (mul_nonneg P.h0 (RMUA.D_nonneg h0 h1))
theorem D_le_one {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : D P q ≤ 1 := by
  rw [← avg_const P 1]; exact avg_mono P fun k _ _ => RMUA.D_le_one h0 h1
theorem dD_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ dD P q :=
  add_nonneg (mul_nonneg (one_sub_pos P).le (RMUA.dD_nonneg h0 h1))
    (mul_nonneg P.h0 (RMUA.dD_nonneg h0 h1))
theorem dD_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < dD P q :=
  add_pos_of_pos_of_nonneg (mul_pos (one_sub_pos P) (RMUA.dD_pos P.hm P.hmn h0 h1))
    (mul_nonneg P.h0 (RMUA.dD_nonneg h0.le h1.le))
theorem L_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < L P q :=
  add_pos_of_pos_of_nonneg (mul_pos (one_sub_pos P) (RMUA.L_pos P.hm h0 h1))
    (mul_nonneg P.h0 (RMUA.L_nonneg h0 h1.le))
theorem I_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ I P q :=
  add_nonneg (mul_nonneg (one_sub_pos P).le (RMUA.I_nonneg h0 h1))
    (mul_nonneg P.h0 (RMUA.I_nonneg h0 h1))
theorem I_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < I P q :=
  add_pos_of_pos_of_nonneg (mul_pos (one_sub_pos P) (RMUA.I_pos P.hm h0 h1))
    (mul_nonneg P.h0 (RMUA.I_nonneg h0.le h1.le))

theorem J_strictAntiOn : StrictAntiOn (J P) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_J P).continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  rw [(hasDerivAt_J P q).deriv]
  exact neg_neg_of_pos (mul_pos (sub_pos.2 hq.2) (dD_pos P hq.1 hq.2))

theorem J_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < J P q := by
  have := J_strictAntiOn P ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1
  rwa [J_one] at this

theorem A_strictMonoOn : StrictMonoOn (A P) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_A P).continuousOn fun q hq => ?_
  rw [interior_Icc] at hq
  rw [(hasDerivAt_A P q).deriv]
  exact mul_pos (n_pos P) (D_pos P hq.1.le hq.2)

/-! ### The function `h` increases strictly -/

theorem D_sum (q : ℝ) : D P q = ∑ z ∈ range (P.m + 2),
    (if z < P.m then 1 else if z = P.m then P.θ else 0) * binP (P.n - 1) z q := by
  have e : ∀ z ∈ range P.m, (if z < P.m then (1 : ℝ) else if z = P.m then P.θ else 0) *
      binP (P.n - 1) z q = binP (P.n - 1) z q := fun z hz => by
    rw [if_pos (Finset.mem_range.1 hz), one_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl e]
  unfold D avg
  simp only [RMUA.D_eq_sum P.hmn.le P.hm, RMUA.D_eq_sum P.hmn (hm1 P), Finset.sum_range_succ]
  simp; ring

theorem q_dD_sum (q : ℝ) : q * dD P q = ∑ z ∈ range (P.m + 2),
    (if z = P.m then (1 - P.θ) * P.m else if z = P.m + 1 then P.θ * (P.m + 1) else 0) *
      binP (P.n - 1) z q := by
  have e : ∀ z ∈ range P.m, (if z = P.m then (1 - P.θ) * P.m else
      if z = P.m + 1 then P.θ * (P.m + 1) else 0) * binP (P.n - 1) z q = 0 := fun z hz => by
    have := Finset.mem_range.1 hz
    rw [if_neg (by omega), if_neg (by omega), zero_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl e]
  have h1 := q_mul_dD' P.hm P.hmn.le (two_le_n P) q
  have h2 := q_mul_dD' (hm1 P) P.hmn (two_le_n P) q
  push_cast at h2
  unfold dD avg
  simp; linear_combination (1 - P.θ) * h1 + P.θ * h2

/-- A combination of binomial probabilities as a polynomial in the odds. -/
theorem sum_odds (w : ℕ → ℝ) {q : ℝ} (hq : q < 1) (hw : P.n ≤ P.m + 1 → w (P.m + 1) = 0) :
    ∑ z ∈ range (P.m + 2), w z * binP (P.n - 1) z q = (1 - q) ^ (P.n - 1) *
      ∑ z ∈ range (P.m + 2), w z * (P.n - 1).choose z * (q / (1 - q)) ^ z := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  by_cases h : z ≤ P.n - 1
  · rw [binP_odds h hq]; ring
  · have := P.hmn
    have : z = P.m + 1 := by have := Finset.mem_range.1 hz; omega
    rw [this, hw (by omega)]; ring

theorem odds_lt {q z : ℝ} (hqz : q < z) (hz : z < 1) : q / (1 - q) < z / (1 - z) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- `h` is strictly increasing. -/
theorem h_strictMonoOn : StrictMonoOn (h P) (Ico 0 1) := by
  intro q hq z hz hqz
  have hm := P.hm
  have hmn := P.hmn
  set a : ℕ → ℝ := fun z => (if z < P.m then 1 else if z = P.m then P.θ else 0) * (P.n - 1).choose z
  set c : ℕ → ℝ := fun z => (if z = P.m then (1 - P.θ) * P.m else
    if z = P.m + 1 then P.θ * (P.m + 1) else 0) * (P.n - 1).choose z
  have hD : ∀ q < 1, D P q = (1 - q) ^ (P.n - 1) * ∑ z ∈ range (P.m + 2), a z * (q / (1 - q)) ^ z :=
    fun q hq => by rw [D_sum, sum_odds P _ hq (fun _ => by simp)]
  have hN : ∀ q < 1, q * dD P q =
      (1 - q) ^ (P.n - 1) * ∑ z ∈ range (P.m + 2), c z * (q / (1 - q)) ^ z := by
    intro q hq
    rw [q_dD_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    by_cases h : z ≤ P.n - 1
    · rw [binP_odds h hq]; ring
    · have : (P.n - 1).choose z = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [c, binP, this]
  have dn : ∀ z, 0 ≤ a z := fun z => by
    simp only [a]; have := P.h0
    split_ifs <;> positivity
  have cn : ∀ z, 0 ≤ c z := fun z => by
    simp only [c]; have := P.h0; have := (one_sub_pos P).le
    split_ifs <;> positivity
  have key := poly_ratio_lt (M := P.m + 2) (c := c) (a := a) (x := q / (1 - q)) (y := z / (1 - z))
    (div_nonneg hq.1 (by linarith [hq.2])) (odds_lt hqz hz.2) (fun i hi j hj hij => by
      rcases lt_or_ge i P.m with h1 | h1
      · have : c i = 0 := by simp only [c]; rw [if_neg (by omega), if_neg (by omega), zero_mul]
        rw [this, zero_mul]; exact mul_nonneg (cn _) (dn _)
      · have : a j = 0 := by simp only [a]; rw [if_neg (by omega), if_neg (by omega), zero_mul]
        rw [this, mul_zero]; exact mul_nonneg (cn _) (dn _))
    (j₀ := P.m) (by simp) (by omega) (by
      have h1 : c 0 = 0 := by simp only [c]; rw [if_neg (by omega), if_neg (by omega), zero_mul]
      have h2 : a 0 = 1 := by simp only [a]; rw [if_pos (by omega)]; simp
      have h3 : 0 < c P.m := by
        simp only [c, if_true]
        exact mul_pos (mul_pos (one_sub_pos P) (by exact_mod_cast hm))
          (by exact_mod_cast Nat.choose_pos (by omega))
      rw [h1, h2]; linarith)
  unfold h
  rw [div_lt_div_iff₀ (D_pos P hq.1 hq.2) (D_pos P hz.1 hz.2), hN q hq.2, hN z hz.2, hD q hq.2,
    hD z hz.2]
  have h1 : 0 < (1 - q) ^ (P.n - 1) * (1 - z) ^ (P.n - 1) :=
    mul_pos (pow_pos (by linarith [hq.2]) _) (pow_pos (by linarith [hz.2]) _)
  nlinarith [mul_lt_mul_of_pos_left key h1]

/-! ### The function `γ/(1-q)` increases strictly -/

/-- The number `N` of buyers beyond the `m` who are served fully. -/
def Par.N (P : Par) : ℝ := P.n - P.m

theorem N_ge : 1 ≤ P.N := by
  have : (P.m : ℝ) + 1 ≤ P.n := by exact_mod_cast P.hmn
  unfold Par.N; linarith

/-- `J/(1-q)` as a sum over the number of high rivals. -/
theorem J_sum {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : J P q = (1 - q) * ∑ z ∈ range (P.m + 2),
    (if z < P.m then (P.N - P.θ) / (P.n - z) else if z = P.m then P.θ * (P.N - 1) / P.N else 0) *
      binP (P.n - 1) z q := by
  have key : ∀ k, 1 ≤ k → k ≤ P.n → RMUA.J P.n k q =
      (1 - q) * ∑ j ∈ range k, ((P.n : ℝ) - k) / ((P.n : ℝ) - j) * binP (P.n - 1) j q := by
    intro k hk hkn
    have h2 := gam_eq_sum hk hkn h0 h1
    have h3 := RMUA.D_pos (n := P.n) hk h0 h1
    have h4 : 1 - q ≠ 0 := (sub_pos.2 h1).ne'
    unfold RMUA.gam at h2
    have h5 := (div_eq_div_iff (mul_ne_zero h4 h3.ne') h3.ne').1 h2
    refine mul_right_cancel₀ h3.ne' ?_
    rw [h5]; ring
  unfold J avg
  simp only [key _ P.hm P.hmn.le, key _ (hm1 P) P.hmn, Finset.sum_range_succ]
  have e : ∀ z ∈ range P.m, (if z < P.m then (P.N - P.θ) / ((P.n : ℝ) - z) else
      if z = P.m then P.θ * (P.N - 1) / P.N else 0) * binP (P.n - 1) z q =
      (1 - P.θ) * (((P.n : ℝ) - P.m) / ((P.n : ℝ) - z) * binP (P.n - 1) z q) +
      P.θ * (((P.n : ℝ) - (P.m + 1 : ℕ)) / ((P.n : ℝ) - z) * binP (P.n - 1) z q) := fun z hz => by
    rw [if_pos (Finset.mem_range.1 hz)]; push_cast; unfold Par.N; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [lt_irrefl, if_false, if_true, show ¬ P.m + 1 < P.m by omega,
    show ¬ P.m + 1 = P.m by omega]
  push_cast; unfold Par.N; ring

theorem gamDiv_eq {q : ℝ} (h1 : q < 1) :
    gam P q / (1 - q) = J P q / ((1 - q) * (1 - q)) / D P q := by
  unfold gam; have : 1 - q ≠ 0 := (sub_pos.2 h1).ne'
  rw [div_div, div_div]; ring

theorem sum_shift (f : ℕ → ℝ) (x : ℝ) {M : ℕ} (hf : f (M + 1) = 0) :
    ∑ z ∈ range (M + 2), (if z = 0 then 0 else f (z - 1)) * x ^ z =
      x * ∑ z ∈ range (M + 2), f z * x ^ z := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun z => f z * x ^ z), hf, zero_mul, add_zero,
    Finset.mul_sum]
  simp only [if_true, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [if_neg (by omega), Nat.add_sub_cancel, pow_succ]; ring

/-- `γ/(1-q)` is strictly increasing. -/
theorem gam_div_strictMonoOn : StrictMonoOn (fun q => gam P q / (1 - q)) (Ico 0 1) := by
  intro q hq z hz hqz
  have hm := P.hm
  have hmn := P.hmn
  have hN := N_ge P
  have hθ0 := P.h0
  have hθ1 := P.h1
  have hNn : (P.n : ℝ) = P.N + P.m := by unfold Par.N; ring
  set ch : ℕ → ℝ := fun z => ((P.n - 1).choose z : ℝ) with hch
  have chp : ∀ z, 0 ≤ ch z := fun z => Nat.cast_nonneg _
  set a : ℕ → ℝ := fun z => (if z < P.m then 1 else if z = P.m then P.θ else 0) * ch z with ha
  set w : ℕ → ℝ := fun z => if z < P.m then (P.N - P.θ) / (P.n - z) else
    if z = P.m then P.θ * (P.N - 1) / P.N else 0 with hw
  -- multiply by `1+ρ`
  set c : ℕ → ℝ := fun z => w z * ch z + (if z = 0 then 0 else w (z - 1) * ch (z - 1)) with hc
  have hD : ∀ q < 1, D P q = (1 - q) ^ (P.n - 1) * ∑ z ∈ range (P.m + 2), a z * (q / (1 - q)) ^ z :=
    fun q hq => by rw [D_sum, sum_odds P _ hq (fun _ => by simp)]
  have hwtop : w (P.m + 1) = 0 := by simp [hw]
  have hJ : ∀ q, 0 ≤ q → q < 1 → J P q / ((1 - q) * (1 - q)) =
      (1 - q) ^ (P.n - 1) * ∑ z ∈ range (P.m + 2), c z * (q / (1 - q)) ^ z := by
    intro q h0 h1
    have h2 : 1 - q ≠ 0 := (sub_pos.2 h1).ne'
    have h3 : (1 - q)⁻¹ = 1 + q / (1 - q) := by field_simp; ring
    have h4 : ∑ z ∈ range (P.m + 2), c z * (q / (1 - q)) ^ z =
        (1 + q / (1 - q)) * ∑ z ∈ range (P.m + 2), w z * ch z * (q / (1 - q)) ^ z := by
      have e : ∑ z ∈ range (P.m + 2), (if z = 0 then 0 else w (z - 1) * ch (z - 1)) *
          (q / (1 - q)) ^ z = q / (1 - q) * ∑ z ∈ range (P.m + 2), w z * ch z * (q / (1 - q)) ^ z := by
        exact sum_shift (fun z => w z * ch z) _ (by simp only [hwtop, zero_mul])
      simp only [hc, add_mul, Finset.sum_add_distrib]
      rw [e, one_mul]
    rw [J_sum P h0 h1, sum_odds P w h1 (fun _ => hwtop), h4, ← h3]
    simp only [hch]
    field_simp
  have hNθ : 0 < P.N - P.θ := by linarith
  have hsh : ∀ z, 1 ≤ z → z ≤ P.m → ch (z - 1) * ((P.n : ℝ) - z) = ch z * z := by
    intro z hz hzm
    have := Nat.choose_succ_right_eq (P.n - 1) (z - 1)
    have e1 : z - 1 + 1 = z := by omega
    have e2 : P.n - 1 - (z - 1) = P.n - z := by omega
    rw [e1, e2] at this
    simp only [hch]
    rw [← Nat.cast_sub (by omega)]; exact_mod_cast this.symm
  set r : ℕ → ℝ := fun z => (P.N - P.θ) * (P.n + 1) / (((P.n : ℝ) - z) * (P.n + 1 - z)) with hr
  set R : ℝ := (P.θ * (P.N - 1) * (P.N + 1) + (P.N - P.θ) * P.m) / (P.N * (P.N + 1)) with hR
  have hlow : ∀ z < P.m, c z = ch z * r z := by
    intro z hz
    have h3 : (z : ℝ) + 1 ≤ P.m := by exact_mod_cast hz
    have h1 : (P.n : ℝ) - z ≠ 0 := by rw [hNn]; intro h; linarith
    have h2 : (P.n : ℝ) + 1 - z ≠ 0 := by rw [hNn]; intro h; linarith
    simp only [hc, hw, hr]
    rw [if_pos hz]
    rcases Nat.eq_zero_or_pos z with rfl | h0
    · simp only [if_true, Nat.cast_zero, sub_zero, add_zero] at h1 h2 ⊢; field_simp
    · rw [if_neg (by omega), if_pos (by omega)]
      have h4 := hsh z h0 hz.le
      have h5 : ch (z - 1) = ch z * z / ((P.n : ℝ) - z) := by rw [eq_div_iff h1, h4]
      have h6 : (P.n : ℝ) - ((z - 1 : ℕ) : ℝ) = P.n + 1 - z := by
        rw [Nat.cast_sub h0]; push_cast; ring
      rw [h5, h6]; field_simp; ring
  have htop : c P.m = ch P.m * R := by
    have h4 := hsh P.m hm le_rfl
    have h1 : (P.n : ℝ) - P.m = P.N := rfl
    have h7 : P.N ≠ 0 := by linarith
    have h8 : P.N + 1 ≠ 0 := by linarith
    rw [h1] at h4
    have h5 : ch (P.m - 1) = ch P.m * P.m / P.N := by rw [eq_div_iff h7, h4]
    have h6 : (P.n : ℝ) - ((P.m - 1 : ℕ) : ℝ) = P.N + 1 := by
      rw [Nat.cast_sub hm]; push_cast; unfold Par.N; ring
    simp only [hc, hw, hR, lt_irrefl, if_false, if_true]
    rw [if_neg (by omega), if_pos (by omega), h5, h6]; field_simp
  have hmono : ∀ i < P.m, ∀ j ≤ P.m - 1, i ≤ j → r i ≤ r j := by
    intro i hi j hj hij
    have h1 : (j : ℝ) + 1 ≤ P.m := by exact_mod_cast (by omega : j + 1 ≤ P.m)
    have h2 : (i : ℝ) ≤ j := by exact_mod_cast hij
    simp only [hr]
    have h3 : 0 < (P.n : ℝ) - j := by rw [hNn]; linarith
    refine div_le_div_of_nonneg_left (mul_nonneg hNθ.le (by positivity)) (mul_pos h3 (by linarith)) ?_
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hlast : P.θ * r (P.m - 1) < R := by
    have h1 : (((P.m - 1 : ℕ)) : ℝ) = P.m - 1 := by rw [Nat.cast_sub hm]; simp
    simp only [hr, hR, h1]
    have e1 : (P.n : ℝ) - (P.m - 1) = P.N + 1 := by rw [hNn]; ring
    have e2 : (P.n : ℝ) + 1 - (P.m - 1) = P.N + 2 := by rw [hNn]; ring
    have hN0 : 0 < P.N := by linarith
    have hm' : (1 : ℝ) ≤ P.m := by exact_mod_cast hm
    rw [e1, e2, hNn, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    have key : 0 < P.θ * ((P.N + 1) * (P.N - 2 + P.θ * P.N)) +
        P.m * (P.N - P.θ) * (P.N + 2 - P.θ * P.N) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt P.hmn) with h | h
      · have hN1 : P.N = 1 := by unfold Par.N; rw [← h]; push_cast; ring
        rw [hN1]
        have h9 : 0 < 1 - P.θ := by linarith
        have h10 : 0 < P.m * (3 - P.θ) - 2 * P.θ := by nlinarith
        nlinarith [mul_pos h9 h10]
      · have hN2 : 2 ≤ P.N := by
          have : (P.m : ℝ) + 2 ≤ P.n := by exact_mod_cast h
          unfold Par.N; linarith
        have h9 : 0 ≤ P.θ * ((P.N + 1) * (P.N - 2 + P.θ * P.N)) :=
          mul_nonneg hθ0 (mul_nonneg (by linarith) (by nlinarith [mul_nonneg hθ0 hN0.le]))
        have h10 : 0 < P.N + 2 - P.θ * P.N := by nlinarith
        have := mul_pos (mul_pos (by linarith : (0:ℝ) < P.m) hNθ) h10
        linarith
    have h11 : 0 < P.N + 1 := by linarith
    nlinarith [mul_pos key h11]
  have wn : ∀ z ≤ P.m + 1, 0 ≤ w z := by
    intro z hz
    simp only [hw]
    split_ifs with h1 h2
    · have : (z : ℝ) + 1 ≤ P.m := by exact_mod_cast h1
      exact div_nonneg hNθ.le (by rw [hNn]; linarith)
    · exact div_nonneg (mul_nonneg hθ0 (by linarith)) (by linarith)
    · exact le_rfl
  have cn : ∀ z ≤ P.m + 1, 0 ≤ c z := by
    intro z hz
    simp only [hc]
    refine add_nonneg (mul_nonneg (wn z hz) (chp z)) ?_
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (wn _ (by omega)) (chp _)
  have dn : ∀ z, 0 ≤ a z := fun z => by
    simp only [ha]; refine mul_nonneg ?_ (chp z)
    split_ifs <;> first | exact zero_le_one | exact hθ0 | exact le_rfl
  have dlow : ∀ z < P.m, a z = ch z := fun z hz => by simp [ha, hz]
  have dtop : a P.m = P.θ * ch P.m := by simp [ha]
  have hstep : ∀ i < P.m, P.θ * r i < R := fun i hi =>
    (mul_le_mul_of_nonneg_left (hmono i hi _ le_rfl (by omega)) hθ0).trans_lt hlast
  have chm : 0 < ch P.m := by
    simp only [hch]; exact_mod_cast Nat.choose_pos (by omega)
  have key := poly_ratio_lt (M := P.m + 2) (c := c) (a := a) (x := q / (1 - q)) (y := z / (1 - z))
    (div_nonneg hq.1 (by linarith [hq.2])) (odds_lt hqz hz.2) (fun i hi j hj hij => by
      rw [Finset.mem_range] at hi hj
      rcases lt_trichotomy j P.m with h1 | h1 | h1
      · rw [hlow i (by omega), hlow j h1, dlow i (by omega), dlow j h1]
        have h2 := hmono i (by omega) j (by omega) hij.le
        nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (chp i) (chp j))]
      · subst h1
        rw [hlow i hij, htop, dlow i hij, dtop]
        have h2 := (hstep i hij).le
        nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (chp i) (chp P.m))]
      · have : a j = 0 := by simp only [ha]; rw [if_neg (by omega), if_neg (by omega), zero_mul]
        rw [this, mul_zero]; exact mul_nonneg (cn j (by omega)) (dn i))
    (j₀ := P.m) (by simp) (by omega) (by
      have h0 : ch 0 = 1 := by simp [hch]
      rw [hlow 0 (by omega), htop, dlow 0 (by omega), dtop, h0]
      have := mul_lt_mul_of_pos_left (hstep 0 (by omega)) chm
      linarith)
  simp only
  rw [gamDiv_eq P hq.2, gamDiv_eq P hz.2, div_lt_div_iff₀ (D_pos P hq.1 hq.2) (D_pos P hz.1 hz.2),
    hJ q hq.1 hq.2, hJ z hz.1 hz.2, hD q hq.2, hD z hz.2]
  have h1 : 0 < (1 - q) ^ (P.n - 1) * (1 - z) ^ (P.n - 1) :=
    mul_pos (pow_pos (by linarith [hq.2]) _) (pow_pos (by linarith [hz.2]) _)
  nlinarith [mul_lt_mul_of_pos_left key h1]

end RMUA.Dem
