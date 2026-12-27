import Mathlib

/-!
# Binomial expectations as polynomials in the success probability

`binP m j q` is `P(Bin(m,q) = j)` and `binE m g q` is `E[g(Bin(m,q))]`. The primitives of the paper
(Section 4.1) are `A`, `D`, `C`, `PP` below. The link with i.i.d. draws is in `IID.lean`.
-/

namespace RMUA
open Finset

/-- `P(Bin(m,q)=j)`. -/
noncomputable def binP (m j : ℕ) (q : ℝ) : ℝ := (m.choose j) * q ^ j * (1 - q) ^ (m - j)

/-- `E[g(Bin(m,q))]`. -/
noncomputable def binE (m : ℕ) (g : ℕ → ℝ) (q : ℝ) : ℝ := ∑ j ∈ range (m + 1), g j * binP m j q

theorem binP_nonneg {m j : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ binP m j q := by
  unfold binP
  have : 0 ≤ 1 - q := by linarith
  positivity

theorem binP_pos {m j : ℕ} {q : ℝ} (hj : j ≤ m) (h0 : 0 < q) (h1 : q < 1) : 0 < binP m j q := by
  unfold binP
  have : 0 < 1 - q := by linarith
  have : 0 < m.choose j := Nat.choose_pos hj
  positivity

theorem binP_eq_zero_of_lt {m j : ℕ} (h : m < j) (q : ℝ) : binP m j q = 0 := by
  simp [binP, Nat.choose_eq_zero_of_lt h]

theorem continuous_binP (m j : ℕ) : Continuous (binP m j) := by unfold binP; fun_prop

theorem continuous_binE (m : ℕ) (g : ℕ → ℝ) : Continuous (binE m g) := by
  unfold binE
  exact continuous_finset_sum _ fun j _ => (continuous_binP m j).const_mul _

theorem sum_binP (m : ℕ) (q : ℝ) : ∑ j ∈ range (m + 1), binP m j q = 1 := by
  have := add_pow q (1 - q) m
  simp only [add_sub_cancel, one_pow] at this
  rw [this]
  exact sum_congr rfl fun j _ => by unfold binP; ring

theorem binE_const (m : ℕ) (c q : ℝ) : binE m (fun _ => c) q = c := by
  simp [binE, ← mul_sum, sum_binP]

theorem binE_add (m : ℕ) (f g : ℕ → ℝ) (q : ℝ) :
    binE m (fun j => f j + g j) q = binE m f q + binE m g q := by
  simp [binE, add_mul, sum_add_distrib]

theorem binE_sub (m : ℕ) (f g : ℕ → ℝ) (q : ℝ) :
    binE m (fun j => f j - g j) q = binE m f q - binE m g q := by
  simp [binE, sub_mul, sum_sub_distrib]

theorem binE_const_mul (m : ℕ) (c : ℝ) (g : ℕ → ℝ) (q : ℝ) :
    binE m (fun j => c * g j) q = c * binE m g q := by
  simp [binE, mul_sum, mul_assoc]

theorem binE_congr {m : ℕ} {f g : ℕ → ℝ} (h : ∀ j ≤ m, f j = g j) (q : ℝ) :
    binE m f q = binE m g q := by
  unfold binE
  exact sum_congr rfl fun j hj => by rw [h j (by simpa [Nat.lt_succ_iff] using hj)]

theorem binE_mono {m : ℕ} {f g : ℕ → ℝ} (h : ∀ j ≤ m, f j ≤ g j) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : binE m f q ≤ binE m g q := by
  unfold binE
  exact sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (h j (by simpa [Nat.lt_succ_iff] using hj)) (binP_nonneg h0 h1)

theorem binE_nonneg {m : ℕ} {g : ℕ → ℝ} (h : ∀ j ≤ m, 0 ≤ g j) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) : 0 ≤ binE m g q := by
  have := binE_mono (f := fun _ => 0) h h0 h1
  rwa [binE_const] at this

theorem binE_pos {m : ℕ} {g : ℕ → ℝ} (h : ∀ j ≤ m, 0 ≤ g j) {i : ℕ} (hi : i ≤ m) (hgi : 0 < g i)
    {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < binE m g q := by
  unfold binE
  refine sum_pos' (fun j hj => mul_nonneg (h j (by simpa [Nat.lt_succ_iff] using hj))
    (binP_nonneg h0.le h1.le)) ⟨i, by simpa [Nat.lt_succ_iff] using hi, ?_⟩
  exact mul_pos hgi (binP_pos hi h0 h1)

theorem binE_zero (m : ℕ) (g : ℕ → ℝ) : binE m g 0 = g 0 := by
  unfold binE
  rw [sum_eq_single 0]
  · simp [binP]
  · intro j _ hj; simp [binP, hj]
  · simp

theorem binE_one (m : ℕ) (g : ℕ → ℝ) : binE m g 1 = g m := by
  unfold binE
  rw [sum_eq_single m]
  · simp [binP]
  · intro j hj hj'
    have : m - j ≠ 0 := by simp at hj; omega
    simp [binP, this]
  · simp

theorem binP_succ_succ (m j : ℕ) (q : ℝ) :
    binP (m + 1) (j + 1) q = q * binP m j q + (1 - q) * binP m (j + 1) q := by
  unfold binP
  rcases lt_or_ge j m with h | h
  · have e : m + 1 - (j + 1) = m - j := by omega
    have e2 : m - j = (m - (j + 1)) + 1 := by omega
    rw [Nat.choose_succ_succ, e]
    push_cast
    rw [e2, pow_succ, pow_succ]; ring
  · rcases h.lt_or_eq with h | h
    · simp [Nat.choose_eq_zero_of_lt, h, Nat.lt_succ_of_lt h]
    · subst h; simp [pow_succ]; ring

theorem binP_succ_zero (m : ℕ) (q : ℝ) : binP (m + 1) 0 q = (1 - q) * binP m 0 q := by
  simp [binP, pow_succ]; ring

/-- Conditioning on one draw. -/
theorem binE_succ (m : ℕ) (g : ℕ → ℝ) (q : ℝ) :
    binE (m + 1) g q = q * binE m (fun j => g (j + 1)) q + (1 - q) * binE m g q := by
  have h1 : binE m g q = ∑ j ∈ range (m + 1), g (j + 1) * binP m (j + 1) q + g 0 * binP m 0 q := by
    rw [← sum_range_succ' (fun j => g j * binP m j q) (m + 1), sum_range_succ]
    simp [binE, binP_eq_zero_of_lt]
  rw [h1]
  unfold binE
  rw [sum_range_succ' _ (m + 1), binP_succ_zero, mul_add, mul_sum, mul_sum]
  simp_rw [binP_succ_succ, mul_add, sum_add_distrib]
  rw [add_assoc]
  congr 1
  · exact sum_congr rfl fun j _ => by ring
  · congr 1
    · exact sum_congr rfl fun j _ => by ring
    · ring

/-- `d/dq E[g(Bin(m,q))] = m E[g(Z+1)-g(Z)]`, `Z ~ Bin(m-1,q)`. -/
theorem hasDerivAt_binE (m : ℕ) (g : ℕ → ℝ) (q : ℝ) :
    HasDerivAt (binE m g) (m * binE (m - 1) (fun j => g (j + 1) - g j) q) q := by
  induction m generalizing g with
  | zero =>
    have : binE 0 g = fun _ => g 0 := by ext x; simp [binE, binP]
    rw [this]; simpa using hasDerivAt_const q (g 0)
  | succ m ih =>
    have e : binE (m + 1) g = fun q => q * binE m (fun j => g (j + 1)) q + (1 - q) * binE m g q :=
      funext (binE_succ m g)
    rw [e]
    have h := ((hasDerivAt_id q).mul (ih fun j => g (j + 1))).add
      (((hasDerivAt_id q).const_sub 1).mul (ih g))
    refine h.congr_deriv ?_
    simp only [id, Nat.add_sub_cancel]
    rcases m with _ | m
    · simp [binE, binP]; ring
    · rw [binE_succ m (fun j => g (j + 1) - g j)]
      have := binE_sub (m + 1) (fun j => g (j + 1)) g q
      simp only [binE_succ m] at this ⊢
      simp only [Nat.add_sub_cancel]
      push_cast
      linear_combination (-1 : ℝ) * this

theorem deriv_binE (m : ℕ) (g : ℕ → ℝ) :
    deriv (binE m g) = fun q => m * binE (m - 1) (fun j => g (j + 1) - g j) q :=
  funext fun q => (hasDerivAt_binE m g q).deriv

theorem contDiff_binE (m : ℕ) (g : ℕ → ℝ) {r : WithTop ℕ∞} : ContDiff ℝ r (binE m g) := by
  unfold binE binP
  fun_prop

/-- Size-biasing: `E[Y g(Y)] = m q E[g(Z+1)]`. -/
theorem binE_id_mul (m : ℕ) (g : ℕ → ℝ) (q : ℝ) :
    binE m (fun j => j * g j) q = m * q * binE (m - 1) (fun j => g (j + 1)) q := by
  rcases m with _ | m
  · simp [binE]
  · unfold binE
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    unfold binP
    have h := Nat.add_one_mul_choose_eq m j
    have h' : ((m : ℝ) + 1) * m.choose j = (m + 1).choose (j + 1) * ((j : ℝ) + 1) := by
      exact_mod_cast h
    have e : m + 1 - (j + 1) = m - j := by omega
    rw [e]; push_cast
    linear_combination (-g (j + 1) * q ^ (j + 1) * (1 - q) ^ (m - j)) * h'

/-- The recursion `(j+1)(1-q)P(j+1) = (m-j) q P(j)`. -/
theorem binP_step (m j : ℕ) (q : ℝ) :
    ((j : ℝ) + 1) * (1 - q) * binP m (j + 1) q = ((m : ℝ) - j) * q * binP m j q := by
  rcases lt_or_ge j m with h | h
  · unfold binP
    have h1 := Nat.choose_succ_right_eq m j
    have h2 : (m.choose (j + 1) : ℝ) * (j + 1) = m.choose j * ((m : ℝ) - j) := by
      rw [← Nat.cast_sub h.le]; exact_mod_cast h1
    have e2 : m - j = (m - (j + 1)) + 1 := by omega
    rw [e2, pow_succ, pow_succ]
    linear_combination (q ^ j * q * (1 - q) ^ (m - (j + 1)) * (1 - q)) * h2
  · rcases h.lt_or_eq with h | h
    · simp [binP, Nat.choose_eq_zero_of_lt, h, Nat.lt_succ_of_lt h]
    · subst h; simp [binP]

/-- Chebyshev-type comparison under a monotone likelihood ratio. -/
theorem sum_mul_sum_le {s : Finset ℕ} {f p q : ℕ → ℝ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → f i ≤ f j)
    (hpq : ∀ i ∈ s, ∀ j ∈ s, i < j → p j * q i ≤ p i * q j) :
    (∑ i ∈ s, f i * p i) * (∑ i ∈ s, q i) ≤ (∑ i ∈ s, f i * q i) * (∑ i ∈ s, p i) := by
  have key : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f j - f i) * (p i * q j - p j * q i) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    rcases lt_trichotomy i j with h | h | h
    · exact mul_nonneg (by linarith [hf i hi j hj h]) (by linarith [hpq i hi j hj h])
    · subst h; simp
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hf j hj i hi h])
        (by linarith [hpq j hj i hi h])
  have e : ∑ i ∈ s, ∑ j ∈ s, (f j - f i) * (p i * q j - p j * q i) =
      2 * ((∑ i ∈ s, f i * q i) * (∑ i ∈ s, p i) - (∑ i ∈ s, f i * p i) * (∑ i ∈ s, q i)) := by
    have h1 : ∀ i j, (f j - f i) * (p i * q j - p j * q i) =
      p i * (f j * q j) - (f j * p j) * q i - (f i * p i) * q j + (f i * q i) * p j := by
      intros; ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
    ring
  rw [e] at key
  linarith

/-- Strict version: one strictly ordered pair suffices. -/
theorem sum_mul_sum_lt {s : Finset ℕ} {f p q : ℕ → ℝ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → f i ≤ f j)
    (hpq : ∀ i ∈ s, ∀ j ∈ s, i < j → p j * q i ≤ p i * q j)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hfab : f a < f b)
    (hpab : p b * q a < p a * q b) :
    (∑ i ∈ s, f i * p i) * (∑ i ∈ s, q i) < (∑ i ∈ s, f i * q i) * (∑ i ∈ s, p i) := by
  have hnn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (f j - f i) * (p i * q j - p j * q i) := by
    intro i hi j hj
    rcases lt_trichotomy i j with h | h | h
    · exact mul_nonneg (by linarith [hf i hi j hj h]) (by linarith [hpq i hi j hj h])
    · subst h; simp
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hf j hj i hi h])
        (by linarith [hpq j hj i hi h])
  have key : 0 < ∑ i ∈ s, ∑ j ∈ s, (f j - f i) * (p i * q j - p j * q i) := by
    refine sum_pos' (fun i hi => sum_nonneg (hnn i hi)) ⟨a, ha, ?_⟩
    exact sum_pos' (hnn a ha) ⟨b, hb, mul_pos (by linarith) (by linarith)⟩
  have e : ∑ i ∈ s, ∑ j ∈ s, (f j - f i) * (p i * q j - p j * q i) =
      2 * ((∑ i ∈ s, f i * q i) * (∑ i ∈ s, p i) - (∑ i ∈ s, f i * p i) * (∑ i ∈ s, q i)) := by
    have h1 : ∀ i j, (f j - f i) * (p i * q j - p j * q i) =
      p i * (f j * q j) - (f j * p j) * q i - (f i * p i) * q j + (f i * q i) * p j := by
      intros; ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
    ring
  rw [e] at key
  linarith

theorem binP_mlr {m : ℕ} {q z : ℝ} (hq : 0 ≤ q) (hqz : q ≤ z) (hz : z ≤ 1) {i j : ℕ} (hij : i < j)
    (hj : j ≤ m) : binP m j q * binP m i z ≤ binP m i q * binP m j z := by
  unfold binP
  have e1 : m - i = (m - j) + (j - i) := by omega
  have e2 : j = i + (j - i) := by omega
  set r := j - i
  have h1 : (q * (1 - z)) ^ r ≤ (z * (1 - q)) ^ r :=
    pow_le_pow_left₀ (mul_nonneg hq (by linarith)) (by nlinarith) r
  rw [mul_pow, mul_pow] at h1
  have e3 : q ^ j = q ^ i * q ^ r := by rw [← pow_add]; congr 1
  have e4 : z ^ j = z ^ i * z ^ r := by rw [← pow_add]; congr 1
  rw [e1, pow_add, pow_add, e3, e4]
  have hz0 : 0 ≤ z := hq.trans hqz
  have h1q : 0 ≤ 1 - q := by linarith
  have h1z : 0 ≤ 1 - z := by linarith
  have h2 : 0 ≤ (m.choose j : ℝ) * m.choose i * q ^ i * z ^ i * (1 - q) ^ (m - j) *
    (1 - z) ^ (m - j) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

theorem binP_mlr_strict {m : ℕ} {q z : ℝ} (hq : 0 < q) (hqz : q < z) (hz : z < 1) {i j : ℕ}
    (hij : i < j) (hj : j ≤ m) : binP m j q * binP m i z < binP m i q * binP m j z := by
  unfold binP
  have e1 : m - i = (m - j) + (j - i) := by omega
  have e2 : j = i + (j - i) := by omega
  have hr : j - i ≠ 0 := by omega
  set r := j - i
  have h1 : (q * (1 - z)) ^ r < (z * (1 - q)) ^ r :=
    pow_lt_pow_left₀ (by nlinarith) (mul_nonneg hq.le (by linarith)) hr
  rw [mul_pow, mul_pow] at h1
  have e3 : q ^ j = q ^ i * q ^ r := by rw [← pow_add]; congr 1
  have e4 : z ^ j = z ^ i * z ^ r := by rw [← pow_add]; congr 1
  rw [e1, pow_add, pow_add, e3, e4]
  have hz0 : 0 < z := hq.trans hqz
  have h1q : 0 < 1 - q := by linarith
  have h1z : 0 < 1 - z := by linarith
  have c1 : (0 : ℝ) < m.choose j := by exact_mod_cast Nat.choose_pos hj
  have c2 : (0 : ℝ) < m.choose i := by exact_mod_cast Nat.choose_pos (hij.le.trans hj)
  have h2 : 0 < (m.choose j : ℝ) * m.choose i * q ^ i * z ^ i * (1 - q) ^ (m - j) *
    (1 - z) ^ (m - j) := by positivity
  nlinarith [mul_lt_mul_of_pos_left h1 h2]

end RMUA
