import RobustMultiUnitAuctions.Pooling

/-!
# One price level under positive dependence (Appendix A.3, proof of Proposition 1)

Let `N` be the number of values above a price level. Under exchangeability `P(N=j)=C(n,j) w_j`, and
affiliation makes `w` log-convex. `level_bound` shows that the expected loss at the level is then at
most the maximum over binomial distributions, equation (A-10).
-/

namespace RMUA
open Finset Set

variable {n k : ℕ}

/-! ### Convex sequences -/

/-- A convex sequence on `{0,…,n}` lies above its supporting lines. -/
theorem seq_support {w : ℕ → ℝ} (hw : ∀ j, j + 2 ≤ n → 2 * w (j + 1) ≤ w j + w (j + 2)) {j i : ℕ}
    (hj : j < n) (hi : i ≤ n) : w j + ((i : ℝ) - j) * (w (j + 1) - w j) ≤ w i := by
  have hd : ∀ m l, l + m < n → w (l + 1) - w l ≤ w (l + m + 1) - w (l + m) := by
    intro m
    induction m with
    | zero => intro l _; exact le_rfl
    | succ m ih =>
      intro l h
      have h1 := ih l (by omega)
      have h2 := hw (l + m) (by omega)
      have e : l + (m + 1) + 1 = l + m + 2 := by omega
      have e' : l + (m + 1) = l + m + 1 := by omega
      rw [e, e']; linarith
  rcases le_total j i with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hd m j (by omega)
      rw [← add_assoc]
      push_cast at h1 ⊢; linarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    have key : ∀ m i, j = i + m → w j + ((i : ℝ) - j) * (w (j + 1) - w j) ≤ w i := by
      intro m
      induction m with
      | zero => intro i h; subst h; simp
      | succ m ih =>
        intro i h
        have h1 := ih (i + 1) (by omega)
        have h2 := hd (m + 1) i (by omega)
        rw [← h] at h2
        push_cast at h1 ⊢; linarith
    exact key m i hm

/-- The three-point inequality for a convex sequence. -/
theorem seq_chord {w : ℕ → ℝ} (hw : ∀ j, j + 2 ≤ n → 2 * w (j + 1) ≤ w j + w (j + 2)) {i j l : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ n) :
    ((l : ℝ) - i) * w j ≤ ((l : ℝ) - j) * w i + ((j : ℝ) - i) * w l := by
  rcases hjl.eq_or_lt with rfl | hjl
  · simp
  have h1 := seq_support hw (hjl.trans_le hl) (hij.trans (hjl.le.trans hl))
  have h2 := seq_support hw (hjl.trans_le hl) hl
  have h3 : (0 : ℝ) ≤ (l : ℝ) - j := by have : (j : ℝ) < l := by exact_mod_cast hjl
                                        linarith
  have h4 : (0 : ℝ) ≤ (j : ℝ) - i := by have : (i : ℝ) ≤ j := by exact_mod_cast hij
                                        linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h4]

/-- If `ψ` is positive exactly on a set of consecutive integers and `w` is convex, an affine
function lies above `w` where `ψ>0` and below `w` elsewhere. -/
theorem exists_affine {w ψ : ℕ → ℝ}
    (hw : ∀ j, j + 2 ≤ n → 2 * w (j + 1) ≤ w j + w (j + 2))
    (hψ : ∀ i j l, i ≤ j → j ≤ l → l ≤ n → 0 < ψ i → 0 < ψ l → 0 < ψ j) :
    ∃ α β : ℝ, ∀ j ≤ n, ψ j * (w j - (α + β * j)) ≤ 0 := by
  classical
  set P : Finset ℕ := (range (n + 1)).filter fun j => 0 < ψ j with hP
  have hmem : ∀ j, j ∈ P ↔ j ≤ n ∧ 0 < ψ j := fun j => by simp [hP]
  rcases P.eq_empty_or_nonempty with h0 | h0
  · -- `ψ` is never positive; take a line below `w`
    have hneg : ∀ j ≤ n, ψ j ≤ 0 := fun j hj => by
      by_contra h
      have : j ∈ P := (hmem j).2 ⟨hj, not_le.1 h⟩
      rw [h0] at this; simp at this
    refine ⟨-∑ i ∈ range (n + 1), |w i|, 0, fun j hj => ?_⟩
    refine mul_nonpos_of_nonpos_of_nonneg (hneg j hj) ?_
    have := single_le_sum (f := fun i => |w i|) (fun _ _ => abs_nonneg _)
      (mem_range.2 (Nat.lt_succ_of_le hj))
    simp only at this
    linarith [neg_abs_le (w j)]
  set i₀ := P.min' h0
  set i₁ := P.max' h0
  have h1 := (hmem i₀).1 (P.min'_mem h0)
  have h2 := (hmem i₁).1 (P.max'_mem h0)
  have hle : i₀ ≤ i₁ := P.min'_le _ (P.max'_mem h0)
  have hin : ∀ j, i₀ ≤ j → j ≤ i₁ → 0 < ψ j := fun j h h' => hψ i₀ j i₁ h h' h2.1 h1.2 h2.2
  have hlo : ∀ j ≤ n, j < i₀ → ψ j ≤ 0 := fun j hj h => by
    by_contra hc
    exact absurd (P.min'_le j ((hmem j).2 ⟨hj, not_le.1 hc⟩)) (not_le.2 h)
  have hhi : ∀ j ≤ n, i₁ < j → ψ j ≤ 0 := fun j hj h => by
    by_contra hc
    exact absurd (P.le_max' j ((hmem j).2 ⟨hj, not_le.1 hc⟩)) (not_le.2 h)
  suffices H : ∃ α β : ℝ, (∀ j, i₀ ≤ j → j ≤ i₁ → w j ≤ α + β * j) ∧
      (∀ j < i₀, α + β * j ≤ w j) ∧ (∀ j ≤ n, i₁ < j → α + β * j ≤ w j) by
    obtain ⟨α, β, ha, hb, hc⟩ := H
    refine ⟨α, β, fun j hj => ?_⟩
    rcases lt_or_ge j i₀ with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (hlo j hj h) (by linarith [hb j h])
    rcases lt_or_ge i₁ j with h' | h'
    · exact mul_nonpos_of_nonpos_of_nonneg (hhi j hj h') (by linarith [hc j hj h'])
    · exact mul_nonpos_of_nonneg_of_nonpos (hin j h h').le (by linarith [ha j h h'])
  rcases hle.eq_or_lt with he | hlt
  · -- a single positive index: a supporting line
    rcases h2.1.lt_or_eq with hn | hn
    · refine ⟨w i₁ - i₁ * (w (i₁ + 1) - w i₁), w (i₁ + 1) - w i₁, fun j h h' => ?_, fun j h => ?_,
        fun j hj h => ?_⟩
      · have : j = i₁ := by omega
        subst this; linarith
      · linarith [seq_support hw hn (h.le.trans h1.1)]
      · linarith [seq_support hw hn hj]
    · rcases Nat.eq_zero_or_pos n with h0' | h0'
      · refine ⟨w i₁, 0, fun j h h' => ?_, fun j h => ?_, fun j hj h => ?_⟩
        · have : j = i₁ := by omega
          subst this; linarith
        · omega
        · omega
      · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have e : (i₁ : ℝ) = m + 1 := by rw [hn, hm]; push_cast; ring
        have e' : i₁ = m + 1 := by omega
        refine ⟨w (m + 1) - (m + 1) * (w (m + 1) - w m), w (m + 1) - w m, fun j h h' => ?_,
          fun j h => ?_, fun j hj h => ?_⟩
        · have : j = m + 1 := by omega
          subst this; push_cast; linarith
        · have := seq_support hw (j := m) (by omega) (h.le.trans h1.1)
          linarith
        · omega
  · have hpos : (0 : ℝ) < (i₁ : ℝ) - i₀ := by
      have : (i₀ : ℝ) < i₁ := by exact_mod_cast hlt
      linarith
    have e : ∀ x : ℝ, w i₀ - i₀ * ((w i₁ - w i₀) / (i₁ - i₀)) + (w i₁ - w i₀) / (i₁ - i₀) * x =
        ((i₁ - x) * w i₀ + (x - i₀) * w i₁) / (i₁ - i₀) := fun x => by field_simp; ring
    refine ⟨w i₀ - i₀ * ((w i₁ - w i₀) / (i₁ - i₀)), (w i₁ - w i₀) / (i₁ - i₀), fun j h h' => ?_,
      fun j h => ?_, fun j hj h => ?_⟩
    · rw [e, le_div_iff₀ hpos]; linarith [seq_chord hw h h' h2.1]
    · rw [e, div_le_iff₀ hpos]; linarith [seq_chord hw h.le hle h2.1]
    · rw [e, div_le_iff₀ hpos]; linarith [seq_chord hw hle h.le hj]

/-! ### Comparison with binomial counts -/

/-- **Equation (A-10), interior maximizer.** `w` is the sequence with `P(N=j)=C(n,j) w_j`. -/
theorem level_bound {φ w : ℕ → ℝ} {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    (hmax : ∀ z ∈ Set.Icc (0 : ℝ) 1, binE n φ z ≤ binE n φ q)
    (hφ : ∀ c i j l, i ≤ j → j ≤ l → l ≤ n → c < φ i → c < φ l → c < φ j)
    (hw0 : ∀ j, 0 ≤ w j) (hlog : ∀ j, j + 2 ≤ n → w (j + 1) ^ 2 ≤ w j * w (j + 2))
    (hsum : ∑ j ∈ range (n + 1), (n.choose j : ℝ) * w j = 1) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * w j * φ j ≤ binE n φ q := by
  set ψ : ℕ → ℝ := fun j => φ j - binE n φ q with hψd
  have h1q : 0 < 1 - q := sub_pos.2 h1
  have hψ0 : binE n ψ q = 0 := by rw [hψd, binE_sub, binE_const, sub_self]
  -- the derivative vanishes
  have hder : (n : ℝ) * binE (n - 1) (fun j => ψ (j + 1) - ψ j) q = 0 := by
    have h2 : IsLocalMax (binE n φ) q := by
      filter_upwards [Ioo_mem_nhds h0 h1] with z hz using hmax z ⟨hz.1.le, hz.2.le⟩
    have h3 := h2.hasDerivAt_eq_zero (hasDerivAt_binE n φ q)
    rw [← h3]; congr 1
    exact binE_congr (fun j _ => by simp only [hψd]; ring) q
  have hψ1 : binE n (fun j => j * ψ j) q = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [binE]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hder
    have h2 : binE m (fun j => ψ (j + 1)) q = binE m ψ q := by
      have h4 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have := (mul_eq_zero.1 hder).resolve_left h4
      rw [binE_sub m (fun j => ψ (j + 1)) ψ] at this; linarith
    rw [binE_succ, h2] at hψ0
    rw [binE_id_mul, Nat.add_sub_cancel, h2]
    have : binE m ψ q = 0 := by linarith
    rw [this, mul_zero]
  -- the tilted sequence is convex
  set b : ℕ → ℝ := fun j => q ^ j * (1 - q) ^ (n - j) with hb
  have hbpos : ∀ j, 0 < b j := fun j => by positivity
  set W : ℕ → ℝ := fun j => w j / b j with hW
  have hWb : ∀ j, W j * b j = w j := fun j => div_mul_cancel₀ _ (hbpos j).ne'
  have hW0 : ∀ j, 0 ≤ W j := fun j => div_nonneg (hw0 j) (hbpos j).le
  have hconv : ∀ j, j + 2 ≤ n → 2 * W (j + 1) ≤ W j + W (j + 2) := by
    intro j hj
    have e : b (j + 1) ^ 2 = b j * b (j + 2) := by
      have e1 : n - j = (n - (j + 2)) + 2 := by omega
      have e2 : n - (j + 1) = (n - (j + 2)) + 1 := by omega
      simp only [hb]; rw [e1, e2]; ring
    have h3 : W (j + 1) ^ 2 ≤ W j * W (j + 2) := by
      simp only [hW]
      rw [div_pow, div_mul_div_comm, e]
      exact div_le_div_of_nonneg_right (hlog j hj) (mul_pos (hbpos _) (hbpos _)).le
    refine le_of_sq_le_sq ?_ (add_nonneg (hW0 _) (hW0 _))
    nlinarith [sq_nonneg (W j - W (j + 2))]
  obtain ⟨α, β, hαβ⟩ := exists_affine (ψ := ψ) hconv fun i j l hij hjl hl hi hl' => by
    simp only [hψd, sub_pos] at hi hl' ⊢
    exact hφ _ i j l hij hjl hl hi hl'
  have e1 : ∑ j ∈ range (n + 1), (n.choose j : ℝ) * w j * φ j - binE n φ q =
      ∑ j ∈ range (n + 1), binP n j q * (ψ j * W j) := by
    have : binE n φ q = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * w j * binE n φ q := by
      rw [← sum_mul, hsum, one_mul]
    nth_rewrite 1 [this]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h4 : binP n j q = n.choose j * b j := by simp only [binP, hb]; ring
    rw [h4]; simp only [hψd]
    linear_combination (-(n.choose j : ℝ) * (φ j - binE n φ q)) * hWb j
  have e2 : ∑ j ∈ range (n + 1), binP n j q * (ψ j * W j) =
      ∑ j ∈ range (n + 1), binP n j q * (ψ j * (W j - (α + β * j))) := by
    have h5 : ∑ j ∈ range (n + 1), binP n j q * (ψ j * (W j - (α + β * j))) =
        ∑ j ∈ range (n + 1), binP n j q * (ψ j * W j) - α * binE n ψ q -
          β * binE n (fun j => j * ψ j) q := by
      unfold binE
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h5, hψ0, hψ1]; ring
  have h6 : ∑ j ∈ range (n + 1), binP n j q * (ψ j * (W j - (α + β * j))) ≤ 0 :=
    sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (binP_nonneg h0.le h1.le)
      (hαβ j (by simpa [Nat.lt_succ_iff] using hj))
  linarith

/-! ### The loss at one level as a function of the number of high values -/

/-- `φ_t(j)` of Appendix A.3, with `α=t g_V(t)`, `β=(t-a) g_P(t)`, `K=G(t)`. -/
noncomputable def levelφ (n k : ℕ) (lam α β K : ℝ) (j : ℕ) : ℝ :=
  (lam - α) * ((min j k : ℕ) : ℝ) - β * bfun n k j - K * (k * if k < j then 1 else 0)

variable {lam α β K : ℝ}

theorem binE_levelφ (q : ℝ) : binE n (levelφ n k lam α β K) q = ell n k lam α β K q := by
  unfold levelφ ell AP
  rw [binE_sub n (fun j => (lam - α) * ((min j k : ℕ) : ℝ) - β * bfun n k j)
    (fun j => K * (k * if k < j then 1 else 0)), binE_sub n (fun j => (lam - α) * ((min j k : ℕ) : ℝ)),
    binE_const_mul, binE_const_mul, binE_const_mul, binE_const_mul]
  rfl

/-- The values above any level `c` are taken at consecutive integers. -/
theorem levelφ_consecutive (hkn : k < n) (hβ : 0 ≤ β) (hK : 0 ≤ K) (c : ℝ) (i j l : ℕ)
    (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ n) (hi : c < levelφ n k lam α β K i)
    (hl' : c < levelφ n k lam α β K l) : c < levelφ n k lam α β K j := by
  have hhigh : ∀ j, k < j → levelφ n k lam α β K j = (lam - α) * k - β * k - K * k := by
    intro j hj; unfold levelφ bfun
    rw [min_eq_right hj.le, if_neg (by omega), if_pos hj, mul_one]
  have hnk : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  -- concavity on `{0,…,k}`
  have hconc : ∀ j, j + 2 ≤ k → levelφ n k lam α β K j + levelφ n k lam α β K (j + 2) ≤
      2 * levelφ n k lam α β K (j + 1) := by
    intro j hj
    unfold levelφ bfun
    rw [min_eq_left (by omega : j ≤ k), min_eq_left hj, min_eq_left (by omega : j + 1 ≤ k),
      if_pos (by omega : j ≤ k), if_pos hj, if_pos (by omega : j + 1 ≤ k),
      if_neg (by omega : ¬ k < j), if_neg (by omega : ¬ k < j + 2), if_neg (by omega : ¬ k < j + 1)]
    have h1 : (0 : ℝ) < (n : ℝ) - j - 1 := by
      have : (j : ℝ) + 2 ≤ n := by exact_mod_cast hj.trans hkn.le
      linarith
    have key : 2 * (((j + 1 : ℕ) : ℝ) * ((n : ℝ) - k) / ((n : ℝ) - (j + 1 : ℕ) + 1)) ≤
        (j : ℝ) * ((n : ℝ) - k) / ((n : ℝ) - j + 1) +
          ((j + 2 : ℕ) : ℝ) * ((n : ℝ) - k) / ((n : ℝ) - (j + 2 : ℕ) + 1) := by
      push_cast
      have e1 : (n : ℝ) - (j + 1) + 1 = ((n : ℝ) - j - 1) + 1 := by ring
      have e2 : (n : ℝ) - j + 1 = ((n : ℝ) - j - 1) + 2 := by ring
      have e3 : (n : ℝ) - (j + 2) + 1 = (n : ℝ) - j - 1 := by ring
      rw [e1, e2, e3]
      set x := (n : ℝ) - j - 1
      have hj' : (j : ℝ) = n - 1 - x := by simp only [x]; ring
      rw [← sub_nonneg]
      have : (j : ℝ) * ((n : ℝ) - k) / (x + 2) + (j + 2) * ((n : ℝ) - k) / x -
          2 * ((j + 1) * ((n : ℝ) - k) / (x + 1)) =
          ((n : ℝ) - k) * (2 * (n + 1)) / ((x + 2) * x * (x + 1)) := by
        rw [hj']; field_simp; ring
      rw [this]; positivity
    push_cast at key ⊢
    nlinarith [mul_le_mul_of_nonneg_left key hβ]
  have hk' : levelφ n k lam α β K (k + 1) ≤ levelφ n k lam α β K k := by
    rw [hhigh _ (Nat.lt_succ_self k)]
    unfold levelφ bfun
    rw [min_self, if_pos le_rfl, if_neg (lt_irrefl _), mul_zero, mul_zero, sub_zero]
    have h1 : (k : ℝ) * ((n : ℝ) - k) / ((n : ℝ) - k + 1) ≤ k := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hK (Nat.cast_nonneg (α := ℝ) k)]
  rcases lt_or_ge k j with hj | hj
  · rw [hhigh j hj, ← hhigh l (hj.trans_le hjl)]; exact hl'
  -- reduce to `l ≤ k`
  obtain ⟨l', hl1, hl2, hl3⟩ : ∃ l', j ≤ l' ∧ l' ≤ k ∧ c < levelφ n k lam α β K l' := by
    rcases le_or_gt l k with h | h
    · exact ⟨l, hjl, h, hl'⟩
    · refine ⟨k, hj, le_rfl, ?_⟩
      rw [hhigh l h, ← hhigh (k + 1) (Nat.lt_succ_self k)] at hl'
      exact hl'.trans_le hk'
  rcases hl1.eq_or_lt with rfl | h
  · exact hl3
  have h1 := seq_chord (n := k) (w := fun j => -levelφ n k lam α β K j)
    (fun j hj => by linarith [hconc j hj]) hij h.le hl2
  have h2 : (0 : ℝ) < (l' : ℝ) - j := by
    have : (j : ℝ) < l' := by exact_mod_cast h
    linarith
  have h3 : (0 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  simp only at h1
  by_contra hcon
  have h4 := not_lt.1 hcon
  nlinarith [mul_lt_mul_of_pos_left hi h2, mul_le_mul_of_nonneg_left hl3.le h3,
    mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ (l' : ℝ) - i)]

end RMUA
