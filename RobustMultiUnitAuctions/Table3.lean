import RobustMultiUnitAuctions.RatioTrials

/-!
# Table 3 and the other numbers of Section 7

The table reports shares of the benchmark in percent, rounded to one decimal. A theorem below gives, for each column, real
numbers equal to the ratios of the classes whose percentages round to the entries.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology RatEval

private theorem real_of {r : EReal} {l u : ℚ} (h : ((l : ℝ) : EReal) < r ∧ r < ((u : ℝ) : EReal)) :
    ∃ v : ℝ, r = (v : EReal) ∧ (l : ℝ) < v ∧ v < u := by
  have h1 : r ≠ ⊥ := (lt_of_le_of_lt bot_le h.1).ne'
  have h2 : r ≠ ⊤ := (lt_of_lt_of_le h.2 le_top).ne
  lift r to ℝ using ⟨h2, h1⟩
  exact ⟨r, rfl, EReal.coe_lt_coe_iff.1 h.1, EReal.coe_lt_coe_iff.1 h.2⟩

private theorem e4 : ((1/4 : ℚ) : ℝ) = 1/4 := by norm_num
private theorem e2 : ((1/2 : ℚ) : ℝ) = 1/2 := by norm_num
private theorem e10 : ((1/10 : ℚ) : ℝ) = 1/10 := by norm_num

/-- For one unit a random reserve is optimal among standard mechanisms, also for the ratio. -/
theorem std_eq_rand_single {n : ℕ} (hn : 1 < n) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ratio (standard n 1 a 1) = ratio (randReserve n 1 a 1) := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := proposition6 (n := n) (k := 1) le_rfl hn
  exact (h rfl).2 a ha

theorem det_eq_no {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ratio (detReserve n k a 1) = ratio (noReserve n k a 1) := by
  obtain ⟨_, _, _, _, _, h, _⟩ := proposition6 (n := n) hk hkn
  obtain ⟨_, _, _, h, _⟩ := h a ha
  exact h

/-! ### The bound for standard mechanisms at the pairs in Appendix E.3 -/

theorem std_25_4 : (0.475 : ℝ) < stdNum 8 4 (1/4) (0.415 * 0.320) 0.415 / Wd 8 4 (1/4) (0.415 * 0.320) 0.415 ∧
    stdNum 8 4 (1/4) (0.415 * 0.320) 0.415 / Wd 8 4 (1/4) (0.415 * 0.320) 0.415 < 0.47534 ∧
    ratio (standard 8 4 (1/4) 1) ≤ ((stdNum 8 4 (1/4) (0.415 * 0.320) 0.415 / Wd 8 4 (1/4) (0.415 * 0.320) 0.415 : ℝ) : EReal) := by
  have h := std_bound (n := 8) (k := 4) (a := 1/4) (p := 0.415) (s := 0.320) (ρ' := 0.4753) (ρ := 0.475339) (by norm_num) (by norm_num) 2 1
    (by decide +kernel)
  rw [e4, show ((0.415 : ℚ) : ℝ) = 0.415 by norm_num, show ((0.320 : ℚ) : ℝ) = 0.320 by norm_num] at h
  refine ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2.1 (by norm_num), h.2.2⟩

theorem std_25_7 : (0.434 : ℝ) < stdNum 8 7 (1/4) (0.814 * 0.279) 0.814 / Wd 8 7 (1/4) (0.814 * 0.279) 0.814 ∧
    stdNum 8 7 (1/4) (0.814 * 0.279) 0.814 / Wd 8 7 (1/4) (0.814 * 0.279) 0.814 < 0.43441 ∧
    ratio (standard 8 7 (1/4) 1) ≤ ((stdNum 8 7 (1/4) (0.814 * 0.279) 0.814 / Wd 8 7 (1/4) (0.814 * 0.279) 0.814 : ℝ) : EReal) := by
  have h := std_bound (n := 8) (k := 7) (a := 1/4) (p := 0.814) (s := 0.279) (ρ' := 0.4344) (ρ := 0.434403) (by norm_num) (by norm_num) 2 0
    (by decide +kernel)
  rw [e4, show ((0.814 : ℚ) : ℝ) = 0.814 by norm_num, show ((0.279 : ℚ) : ℝ) = 0.279 by norm_num] at h
  refine ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2.1 (by norm_num), h.2.2⟩

theorem std_5_4 : (0.669 : ℝ) < stdNum 8 4 (1/2) (0.372 * 0.669) 0.372 / Wd 8 4 (1/2) (0.372 * 0.669) 0.372 ∧
    stdNum 8 4 (1/2) (0.372 * 0.669) 0.372 / Wd 8 4 (1/2) (0.372 * 0.669) 0.372 < 0.6698 ∧
    ratio (standard 8 4 (1/2) 1) ≤ ((stdNum 8 4 (1/2) (0.372 * 0.669) 0.372 / Wd 8 4 (1/2) (0.372 * 0.669) 0.372 : ℝ) : EReal) := by
  have h := std_bound (n := 8) (k := 4) (a := 1/2) (p := 0.372) (s := 0.669) (ρ' := 0.66979) (ρ := 0.669795) (by norm_num) (by norm_num) 2 1
    (by decide +kernel)
  rw [e2, show ((0.372 : ℚ) : ℝ) = 0.372 by norm_num, show ((0.669 : ℚ) : ℝ) = 0.669 by norm_num] at h
  refine ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2.1 (by norm_num), h.2.2⟩

theorem std_5_7 : (0.615 : ℝ) < stdNum 8 7 (1/2) (0.767 * 0.576) 0.767 / Wd 8 7 (1/2) (0.767 * 0.576) 0.767 ∧
    stdNum 8 7 (1/2) (0.767 * 0.576) 0.767 / Wd 8 7 (1/2) (0.767 * 0.576) 0.767 < 0.61577 ∧
    ratio (standard 8 7 (1/2) 1) ≤ ((stdNum 8 7 (1/2) (0.767 * 0.576) 0.767 / Wd 8 7 (1/2) (0.767 * 0.576) 0.767 : ℝ) : EReal) := by
  have h := std_bound (n := 8) (k := 7) (a := 1/2) (p := 0.767) (s := 0.576) (ρ' := 0.61576) (ρ := 0.615769) (by norm_num) (by norm_num) 1 0
    (by decide +kernel)
  rw [e2, show ((0.767 : ℚ) : ℝ) = 0.767 by norm_num, show ((0.576 : ℚ) : ℝ) = 0.576 by norm_num] at h
  refine ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2.1 (by norm_num), h.2.2⟩

/-! ### The table -/

/-- One column of Table 3 for eight buyers: `k` units, floor `a`, and the four entries `t₀ t₁ t₂ t₃` in percent.
`v₀ v₁ v₂ v₃` are the ratios of no reserve (equal to that of the best fixed reserve), the best random reserve, the best standard
mechanism and the best mechanism. The first, second and fourth entry are correct to the last digit. The third is too for
one unit, and it is an upper bound for more units. The last two lines give the comparisons in the note to the table and in the text. -/
def Table3Column (k : ℕ) (a t₀ t₁ t₂ t₃ : ℝ) : Prop :=
  ∃ v₀ v₁ v₂ v₃ : ℝ,
    ratio (noReserve 8 k a 1) = (v₀ : EReal) ∧ ratio (detReserve 8 k a 1) = (v₀ : EReal) ∧
    ratio (randReserve 8 k a 1) = (v₁ : EReal) ∧ ratio (standard 8 k a 1) = (v₂ : EReal) ∧
    ratio (univ : Set (Mechanism 8 k a 1)) = (v₃ : EReal) ∧
    |100 * v₀ - t₀| < 0.05 ∧ |100 * v₁ - t₁| < 0.05 ∧
    (if k = 1 then |100 * v₂ - t₂| < 0.05 else 100 * v₂ < t₂) ∧ |100 * v₃ - t₃| < 0.05 ∧
    (k ≠ 1 → v₁ < v₂) ∧ 100 * (v₂ - v₁) < 1.3 ∧ v₂ - v₁ < v₃ - v₂

private theorem column {k : ℕ} {a t₀ t₁ t₂ t₃ : ℝ} {l0 u0 l1 u1 l3 u3 : ℚ} {b : ℝ} (hk : 1 < k) (hkn : k < 8) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : ((l0 : ℝ) : EReal) < ratio (noReserve 8 k a 1) ∧ ratio (noReserve 8 k a 1) < ((u0 : ℝ) : EReal))
    (h1 : ((l1 : ℝ) : EReal) < ratio (randReserve 8 k a 1) ∧ ratio (randReserve 8 k a 1) < ((u1 : ℝ) : EReal))
    (h3 : ((l3 : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 k a 1)) ∧ ratio (univ : Set (Mechanism 8 k a 1)) < ((u3 : ℝ) : EReal))
    (h2 : ratio (standard 8 k a 1) ≤ (b : EReal)) (h12 : ratio (randReserve 8 k a 1) < ratio (standard 8 k a 1))
    (H : 100 * (l0 : ℝ) - t₀ > -0.05 ∧ 100 * (u0 : ℝ) - t₀ < 0.05 ∧ 100 * (l1 : ℝ) - t₁ > -0.05 ∧ 100 * (u1 : ℝ) - t₁ < 0.05 ∧
      100 * (l3 : ℝ) - t₃ > -0.05 ∧ 100 * (u3 : ℝ) - t₃ < 0.05 ∧ 100 * b < t₂ ∧ 100 * (b - l1) < 1.3 ∧ b - l1 < l3 - b) :
    Table3Column k a t₀ t₁ t₂ t₃ := by
  obtain ⟨v0, e0, a0, b0⟩ := real_of h0
  obtain ⟨v1, e1, a1, b1⟩ := real_of h1
  obtain ⟨v3, e3, a3, b3⟩ := real_of h3
  obtain ⟨v2, e2'⟩ : ∃ v : ℝ, ratio (standard 8 k a 1) = (v : EReal) := by
    have q1 : ratio (standard 8 k a 1) ≠ ⊥ := (lt_of_le_of_lt bot_le h12).ne'
    have q2 : ratio (standard 8 k a 1) ≠ ⊤ := (lt_of_le_of_lt h2 (EReal.coe_lt_top _)).ne
    exact ⟨_, (EReal.coe_toReal q2 q1).symm⟩
  rw [e2', EReal.coe_le_coe_iff] at h2
  rw [e1, e2', EReal.coe_lt_coe_iff] at h12
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := H
  refine ⟨v0, v1, v2, v3, e0, (det_eq_no hk.le hkn ha).trans e0, e1, e2', e3, ?_, ?_, ?_, ?_, fun _ => h12, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [if_neg hk.ne']; linarith
  · rw [abs_lt]; constructor <;> linarith
  · linarith
  · linarith

private theorem column1 {a t₀ t₁ t₂ t₃ : ℝ} {l0 u0 l1 u1 l3 u3 : ℚ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : ((l0 : ℝ) : EReal) < ratio (noReserve 8 1 a 1) ∧ ratio (noReserve 8 1 a 1) < ((u0 : ℝ) : EReal))
    (h1 : ((l1 : ℝ) : EReal) < ratio (randReserve 8 1 a 1) ∧ ratio (randReserve 8 1 a 1) < ((u1 : ℝ) : EReal))
    (h3 : ((l3 : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 1 a 1)) ∧ ratio (univ : Set (Mechanism 8 1 a 1)) < ((u3 : ℝ) : EReal))
    (H : 100 * (l0 : ℝ) - t₀ > -0.05 ∧ 100 * (u0 : ℝ) - t₀ < 0.05 ∧ 100 * (l1 : ℝ) - t₁ > -0.05 ∧ 100 * (u1 : ℝ) - t₁ < 0.05 ∧
      100 * (l3 : ℝ) - t₃ > -0.05 ∧ 100 * (u3 : ℝ) - t₃ < 0.05 ∧ t₁ = t₂ ∧ (u1 : ℝ) < l3) :
    Table3Column 1 a t₀ t₁ t₂ t₃ := by
  obtain ⟨v0, e0, a0, b0⟩ := real_of h0
  obtain ⟨v1, e1, a1, b1⟩ := real_of h1
  obtain ⟨v3, e3, a3, b3⟩ := real_of h3
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := H
  refine ⟨v0, v1, v1, v3, e0, (det_eq_no le_rfl (by norm_num) ha).trans e0, e1, (std_eq_rand_single (by norm_num) ha).trans e1, e3,
    ?_, ?_, ?_, ?_, fun h => absurd rfl h, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [if_pos rfl, abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · norm_num
  · linarith

theorem rand_5_1 : ratio (randReserve 8 1 (1/2) 1) = ratio (noReserve 8 1 (1/2) 1) := by
  have h := rand_eq_no (n := 8) (k := 1) (a := 1/2) (p := 98/1000) le_rfl (by norm_num) (by decide +kernel)
  rwa [e2] at h

/-- **Table 3**: guaranteed share of the benchmark for eight buyers, in percent. For one unit the third row equals
the second. -/
theorem table3 :
    Table3Column 1 (1/4) 56.4 56.8 56.8 65.6 ∧ Table3Column 4 (1/4) 42.7 46.3 47.6 55.7 ∧
    Table3Column 7 (1/4) 34.1 43.0 43.5 44.6 ∧ Table3Column 1 (1/2) 75.6 75.6 75.6 80.8 ∧
    Table3Column 4 (1/2) 66.4 66.5 67.0 74.2 ∧ Table3Column 7 (1/2) 59.0 61.1 61.6 64.4 := by
  have a1 := no_25_1; have a2 := no_25_4; have a3 := no_25_7; have a4 := no_5_1; have a5 := no_5_4; have a6 := no_5_7
  have b1 := rand_25_1; have b2 := rand_25_4; have b3 := rand_25_7; have b5 := rand_5_4; have b6 := rand_5_7
  have c1 := opt_25_1; have c2 := opt_25_4; have c3 := opt_25_7; have c4 := opt_5_1; have c5 := opt_5_4; have c6 := opt_5_7
  rw [e4] at a1 a2 a3 b1 b2 b3 c1 c2 c3
  rw [e2] at a4 a5 a6 b5 b6 c4 c5 c6
  have b4 := a4
  rw [← rand_5_1] at b4
  have s2 := rand_lt_std (n := 8) (k := 4) (a := 1/4) (p := 296/1000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have s3 := rand_lt_std (n := 8) (k := 7) (a := 1/4) (p := 644/1000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have s5 := rand_lt_std (n := 8) (k := 4) (a := 1/2) (p := 340/1000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have s6 := rand_lt_std (n := 8) (k := 7) (a := 1/2) (p := 694/1000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  rw [e4] at s2 s3
  rw [e2] at s5 s6
  refine ⟨column1 (by constructor <;> norm_num) a1 b1 c1 (by norm_num),
    column (b := 0.47534) (by norm_num) (by norm_num) (by constructor <;> norm_num) a2 b2 c2
      (std_25_4.2.2.trans (EReal.coe_le_coe_iff.2 std_25_4.2.1.le)) s2 (by norm_num),
    column (b := 0.43441) (by norm_num) (by norm_num) (by constructor <;> norm_num) a3 b3 c3
      (std_25_7.2.2.trans (EReal.coe_le_coe_iff.2 std_25_7.2.1.le)) s3 (by norm_num),
    column1 (by constructor <;> norm_num) a4 b4 c4 (by norm_num),
    column (b := 0.6698) (by norm_num) (by norm_num) (by constructor <;> norm_num) a5 b5 c5
      (std_5_4.2.2.trans (EReal.coe_le_coe_iff.2 std_5_4.2.1.le)) s5 (by norm_num),
    column (b := 0.61577) (by norm_num) (by norm_num) (by constructor <;> norm_num) a6 b6 c6
      (std_5_7.2.2.trans (EReal.coe_le_coe_iff.2 std_5_7.2.1.le)) s6 (by norm_num)⟩

/-- The gains, in percentage points, from randomizing the reserve and from serving lower bidders. -/
def Gains (k : ℕ) (a g₁ g₂ : ℝ) : Prop :=
  ∃ v₀ v₁ v₃ : ℝ, ratio (noReserve 8 k a 1) = (v₀ : EReal) ∧ ratio (randReserve 8 k a 1) = (v₁ : EReal) ∧
    ratio (univ : Set (Mechanism 8 k a 1)) = (v₃ : EReal) ∧ |100 * (v₁ - v₀) - g₁| < 0.05 ∧ |100 * (v₃ - v₁) - g₂| < 0.05

private theorem gains {k : ℕ} {a g₁ g₂ : ℝ} {l0 u0 l1 u1 l3 u3 : ℚ}
    (h0 : ((l0 : ℝ) : EReal) < ratio (noReserve 8 k a 1) ∧ ratio (noReserve 8 k a 1) < ((u0 : ℝ) : EReal))
    (h1 : ((l1 : ℝ) : EReal) < ratio (randReserve 8 k a 1) ∧ ratio (randReserve 8 k a 1) < ((u1 : ℝ) : EReal))
    (h3 : ((l3 : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 k a 1)) ∧ ratio (univ : Set (Mechanism 8 k a 1)) < ((u3 : ℝ) : EReal))
    (H : -0.05 < 100 * ((l1 : ℝ) - u0) - g₁ ∧ 100 * ((u1 : ℝ) - l0) - g₁ < 0.05 ∧
      -0.05 < 100 * ((l3 : ℝ) - u1) - g₂ ∧ 100 * ((u3 : ℝ) - l1) - g₂ < 0.05) : Gains k a g₁ g₂ := by
  obtain ⟨v0, e0, a0, b0⟩ := real_of h0
  obtain ⟨v1, e1, a1, b1⟩ := real_of h1
  obtain ⟨v3, e3, a3, b3⟩ := real_of h3
  obtain ⟨c1, c2, c3, c4⟩ := H
  refine ⟨v0, v1, v3, e0, e1, e3, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

/-- **The gains quoted in Section 7.3.** With one unit, randomizing the reserve adds `0.4` and `0` points and serving lower bidders
another `8.8` and `5.2`. With seven units the gains are `8.9` and `1.6` at `a/b=0.25`, and `2.1` and `3.3` at `a/b=0.5`. -/
theorem table3_gains : Gains 1 (1/4) 0.4 8.8 ∧ Gains 1 (1/2) 0 5.2 ∧ Gains 7 (1/4) 8.9 1.6 ∧ Gains 7 (1/2) 2.1 3.3 := by
  have a1 := no_25_1; have a3 := no_25_7; have a4 := no_5_1; have a6 := no_5_7
  have b1 := rand_25_1; have b3 := rand_25_7; have b6 := rand_5_7
  have c1 := opt_25_1; have c3 := opt_25_7; have c4 := opt_5_1; have c6 := opt_5_7
  rw [e4] at a1 a3 b1 b3 c1 c3
  rw [e2] at a4 a6 b6 c4 c6
  have b4 := a4
  rw [← rand_5_1] at b4
  exact ⟨gains a1 b1 c1 (by norm_num), gains a4 b4 c4 (by norm_num), gains a3 b3 c3 (by norm_num), gains a6 b6 c6 (by norm_num)⟩

/-! ### The optimal ratio for one to eight units -/

private theorem full8 {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {l u : ℚ} (h1 : (l : ℝ) < 1 / (1 - Real.log a)) (h2 : 1 / (1 - Real.log a) < (u : ℝ)) :
    ((l : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 8 a 1)) ∧ ratio (univ : Set (Mechanism 8 8 a 1)) < ((u : ℝ) : EReal) := by
  rw [(ratios_full (n := 8) (by norm_num) ha.1 ha.2).1]
  exact ⟨EReal.coe_lt_coe_iff.2 h1, EReal.coe_lt_coe_iff.2 h2⟩

private theorem full_num (m : ℕ) {x l u : ℚ} (H : 0 < x ∧ x < 1 ∧ x * 2 ^ m ≤ 1 ∧ 0 < l ∧ 0 < u ∧ l * (1 + lnHi m 12 x) < 1 ∧ 1 < u * (1 + lnLo m 12 x)) :
    ((l : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 8 (x : ℝ) 1)) ∧ ratio (univ : Set (Mechanism 8 8 (x : ℝ) 1)) < ((u : ℝ) : EReal) := by
  obtain ⟨h0, h1, hm, hl, hu, c1, c2⟩ := H
  obtain ⟨b1, b2⟩ := ln_bounds m 12 h0 hm
  have h0' : (0 : ℝ) < x := by exact_mod_cast h0
  have h1' : (x : ℝ) < 1 := by exact_mod_cast h1
  have hlg := Real.log_neg h0' h1'
  have g1 := (Rat.cast_lt (K := ℝ)).2 c1
  have g2 := (Rat.cast_lt (K := ℝ)).2 c2
  push_cast at g1 g2
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  refine full8 ⟨h0', h1'⟩ ?_ ?_
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

theorem opt_1_8 : (((302/1000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 8 ((1/10 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 8 ((1/10 : ℚ) : ℝ) 1)) < (((303/1000 : ℚ) : ℝ) : EReal) := full_num 3 (by decide +kernel)
theorem opt_25_8 : (((419/1000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 8 ((1/4 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 8 ((1/4 : ℚ) : ℝ) 1)) < (((4191/10000 : ℚ) : ℝ) : EReal) := full_num 2 (by decide +kernel)
theorem opt_5_8 : (((590/1000 : ℚ) : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 8 ((1/2 : ℚ) : ℝ) 1)) ∧
    ratio (univ : Set (Mechanism 8 8 ((1/2 : ℚ) : ℝ) 1)) < (((591/1000 : ℚ) : ℝ) : EReal) := full_num 1 (by decide +kernel)

private theorem lt_trans' {r r' : EReal} {l u l' u' : ℚ} (h : ((l : ℝ) : EReal) < r ∧ r < ((u : ℝ) : EReal))
    (h' : ((l' : ℝ) : EReal) < r' ∧ r' < ((u' : ℝ) : EReal)) (H : u' ≤ l) : r' < r :=
  h'.2.trans_le ((EReal.coe_le_coe_iff.2 (by exact_mod_cast H)).trans h.1.le)

/-- **Eight buyers (Section 7.3), a special case of Proposition 5(i).** The optimal guarantee falls strictly with the number of units at `a/b = 0.1`, `0.25` and `0.5`. -/
theorem guarantee_falls {k : ℕ} (hk : 1 ≤ k) (hk8 : k < 8) :
    ratio (univ : Set (Mechanism 8 (k + 1) (1/10) 1)) < ratio (univ : Set (Mechanism 8 k (1/10) 1)) ∧
    ratio (univ : Set (Mechanism 8 (k + 1) (1/4) 1)) < ratio (univ : Set (Mechanism 8 k (1/4) 1)) ∧
    ratio (univ : Set (Mechanism 8 (k + 1) (1/2) 1)) < ratio (univ : Set (Mechanism 8 k (1/2) 1)) := by
  rw [← e10, ← e4, ← e2]
  interval_cases k
  · exact ⟨lt_trans' opt_1_1 opt_1_2 (by norm_num), lt_trans' opt_25_1 opt_25_2 (by norm_num), lt_trans' opt_5_1 opt_5_2 (by norm_num)⟩
  · exact ⟨lt_trans' opt_1_2 opt_1_3 (by norm_num), lt_trans' opt_25_2 opt_25_3 (by norm_num), lt_trans' opt_5_2 opt_5_3 (by norm_num)⟩
  · exact ⟨lt_trans' opt_1_3 opt_1_4 (by norm_num), lt_trans' opt_25_3 opt_25_4 (by norm_num), lt_trans' opt_5_3 opt_5_4 (by norm_num)⟩
  · exact ⟨lt_trans' opt_1_4 opt_1_5 (by norm_num), lt_trans' opt_25_4 opt_25_5 (by norm_num), lt_trans' opt_5_4 opt_5_5 (by norm_num)⟩
  · exact ⟨lt_trans' opt_1_5 opt_1_6 (by norm_num), lt_trans' opt_25_5 opt_25_6 (by norm_num), lt_trans' opt_5_5 opt_5_6 (by norm_num)⟩
  · exact ⟨lt_trans' opt_1_6 opt_1_7 (by norm_num), lt_trans' opt_25_6 opt_25_7 (by norm_num), lt_trans' opt_5_6 opt_5_7 (by norm_num)⟩
  · exact ⟨lt_trans' opt_1_7 opt_1_8 (by norm_num), lt_trans' opt_25_7 opt_25_8 (by norm_num), lt_trans' opt_5_7 opt_5_8 (by norm_num)⟩

private theorem widen {r : EReal} {l u : ℚ} {l' u' : ℝ} (h : ((l : ℝ) : EReal) < r ∧ r < ((u : ℝ) : EReal)) (h1 : l' ≤ l) (h2 : (u : ℝ) ≤ u') :
    ∃ v : ℝ, r = (v : EReal) ∧ l' < v ∧ v < u' := by
  obtain ⟨v, e, a, b⟩ := real_of h; exact ⟨v, e, h1.trans_lt a, b.trans_le h2⟩

/-- **Eight buyers and one to eight units (Section 7.3).** The optimal guarantee lies between `30%` and `50.4%` of the benchmark at
`a/b=0.1` (the paper says between about `30%` and `50%`), and between `59%` and `81%` at `a/b=0.5`. -/
theorem guarantee_range {k : ℕ} (hk : 1 ≤ k) (hk8 : k ≤ 8) :
    (∃ v : ℝ, ratio (univ : Set (Mechanism 8 k (1/10) 1)) = (v : EReal) ∧ 0.30 < v ∧ v < 0.504) ∧
    ∃ v : ℝ, ratio (univ : Set (Mechanism 8 k (1/2) 1)) = (v : EReal) ∧ 0.59 < v ∧ v < 0.81 := by
  rw [← e10, ← e2]
  interval_cases k
  · exact ⟨widen opt_1_1 (by norm_num) (by norm_num), widen opt_5_1 (by norm_num) (by norm_num)⟩
  · exact ⟨widen opt_1_2 (by norm_num) (by norm_num), widen opt_5_2 (by norm_num) (by norm_num)⟩
  · exact ⟨widen opt_1_3 (by norm_num) (by norm_num), widen opt_5_3 (by norm_num) (by norm_num)⟩
  · exact ⟨widen opt_1_4 (by norm_num) (by norm_num), widen opt_5_4 (by norm_num) (by norm_num)⟩
  · exact ⟨widen opt_1_5 (by norm_num) (by norm_num), widen opt_5_5 (by norm_num) (by norm_num)⟩
  · exact ⟨widen opt_1_6 (by norm_num) (by norm_num), widen opt_5_6 (by norm_num) (by norm_num)⟩
  · exact ⟨widen opt_1_7 (by norm_num) (by norm_num), widen opt_5_7 (by norm_num) (by norm_num)⟩
  · exact ⟨widen opt_1_8 (by norm_num) (by norm_num), widen opt_5_8 (by norm_num) (by norm_num)⟩

/-- With eight buyers and one unit at `a/b=0.1`, the optimal guarantee is slightly above `50%` (about `50.3%`). -/
theorem guarantee_tenth_single : ((0.503 : ℝ) : EReal) < ratio (univ : Set (Mechanism 8 1 (1/10) 1)) := by
  have h := opt_1_1.1
  rw [e10] at h
  exact lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (by norm_num)) h

/-! ### The cutoff `τ` (Theorem 6) -/

/-- **Values of `τ` for two and three buyers**: `0.098` for two buyers and one unit, `0.016` for three buyers and one unit, `0.212` for three
buyers and two units. Here `τ` is the cutoff of Theorem 6, the only solution of `α₀(τ)=Λ(τ)` in `(0,1)`. -/
theorem tau_values :
    (∃! τ, τ ∈ Set.Ioo (0 : ℝ) 1 ∧ alphaZero 2 1 τ = LamP 2 1 τ) ∧ (∃! τ, τ ∈ Set.Ioo (0 : ℝ) 1 ∧ alphaZero 3 1 τ = LamP 3 1 τ) ∧
    (∃! τ, τ ∈ Set.Ioo (0 : ℝ) 1 ∧ alphaZero 3 2 τ = LamP 3 2 τ) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1, alphaZero 2 1 τ = LamP 2 1 τ → |τ - 0.098| < 0.0005) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1, alphaZero 3 1 τ = LamP 3 1 τ → |τ - 0.016| < 0.0005) ∧
    ∀ τ ∈ Set.Ioo (0 : ℝ) 1, alphaZero 3 2 τ = LamP 3 2 τ → |τ - 0.212| < 0.0005 := by
  refine ⟨existsUnique_tau (by norm_num) (by norm_num), existsUnique_tau (by norm_num) (by norm_num),
    existsUnique_tau (by norm_num) (by norm_num), fun τ hτ h => ?_, fun τ hτ h => ?_, fun τ hτ h => ?_⟩
  · have h1 := lt_tau (n := 2) (k := 1) (x := 976/10000) (by norm_num) (by norm_num) 3 hτ h (by decide +kernel)
    have h2 := tau_lt (n := 2) (k := 1) (x := 979/10000) (by norm_num) (by norm_num) 3 hτ h (by decide +kernel)
    norm_num at h1 h2; rw [abs_lt]; constructor <;> linarith
  · have h1 := lt_tau (n := 3) (k := 1) (x := 1551/100000) (by norm_num) (by norm_num) 5 hτ h (by decide +kernel)
    have h2 := tau_lt (n := 3) (k := 1) (x := 156/10000) (by norm_num) (by norm_num) 5 hτ h (by decide +kernel)
    norm_num at h1 h2; rw [abs_lt]; constructor <;> linarith
  · have h1 := lt_tau (n := 3) (k := 2) (x := 2117/10000) (by norm_num) (by norm_num) 2 hτ h (by decide +kernel)
    have h2 := tau_lt (n := 3) (k := 2) (x := 2120/10000) (by norm_num) (by norm_num) 2 hτ h (by decide +kernel)
    norm_num at h1 h2; rw [abs_lt]; constructor <;> linarith

end RMUA
