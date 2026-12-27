import RobustMultiUnitAuctions.Table3
import RobustMultiUnitAuctions.JointLoss

/-!
# Large markets: Proposition 7(i) and the bounds of Appendix E.3

`large_bounds` proves (E-7) for every `1≤k≤n`. The lower bound uses the reserve distribution of the paper. The upper bound is the bound of
Appendix E.3 for standard mechanisms at the pairs `(k/n, r)` with `r` decreasing to `a`. These distributions have an atom at `a`, and Lemma 4
covers ties there. The paper instead spreads the low values over `(a, a+ε)`.
-/

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a q s : ℝ}

/-! ### Moments of a binomial count -/

theorem binE_id (n : ℕ) (q : ℝ) : binE n (fun j => (j : ℝ)) q = n * q := by
  have h := binE_id_mul n (fun _ => 1) q
  simpa only [mul_one, binE_const] using h

theorem binE_var (n : ℕ) (q : ℝ) : binE n (fun j => ((j : ℝ) - n * q) ^ 2) q = n * q * (1 - q) := by
  have h := binE_id_mul n (fun j => (j : ℝ)) q
  have h2 : binE (n - 1) (fun j => ((j + 1 : ℕ) : ℝ)) q = (n - 1 : ℕ) * q + 1 := by
    have := binE_add (n - 1) (fun j => (j : ℝ)) (fun _ => 1) q
    rw [binE_id, binE_const] at this
    rw [← this]; exact binE_congr (fun j _ => by push_cast; ring) q
  rw [h2] at h
  have e : binE n (fun j => ((j : ℝ) - n * q) ^ 2) q =
      binE n (fun j => (j : ℝ) * j) q - (2 * (n * q)) * binE n (fun j => (j : ℝ)) q + binE n (fun _ => (n * q) ^ 2) q := by
    rw [← binE_const_mul, ← binE_sub, ← binE_add]
    exact binE_congr (fun j _ => by ring) q
  rw [e, h, binE_id, binE_const]
  rcases n with _ | n
  · simp
  · push_cast [Nat.add_sub_cancel]; ring

/-- A bound on the mean absolute deviation, for every `s>0`. The best `s` is the standard deviation. -/
theorem binE_abs_le (n : ℕ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hs : 0 < s) :
    binE n (fun j => |(j : ℝ) - n * q|) q ≤ (n * q * (1 - q) / s + s) / 2 := by
  have h := binE_mono (m := n) (f := fun j => |(j : ℝ) - n * q|)
    (g := fun j => (2 * s)⁻¹ * ((j : ℝ) - n * q) ^ 2 + s / 2) (fun j _ => ?_) h0 h1
  · rw [binE_add, binE_const_mul, binE_var, binE_const] at h
    refine h.trans (le_of_eq ?_); field_simp
  · beta_reduce
    rw [← sq_abs, ← sub_nonneg]
    have : (2 * s)⁻¹ * |(j : ℝ) - n * q| ^ 2 + s / 2 - |(j : ℝ) - n * q| = (|(j : ℝ) - n * q| - s) ^ 2 / (2 * s) := by
      field_simp; ring
    rw [this]; positivity

/-! ### The share of units left when high values are as common as units -/

/-- `δ=E[(k-Y)⁺]/k` in (E-7), with `Y ~ Bin(n,k/n)`. -/
noncomputable def shortfall (n k : ℕ) : ℝ := binE n (fun j => max ((k : ℝ) - j) 0) (k / n) / k

theorem A_eq_short (n k : ℕ) (q : ℝ) : A n k q = k - binE n (fun j => max ((k : ℝ) - j) 0) q := by
  have h := binE_sub n (fun _ => (k : ℝ)) (fun j => max ((k : ℝ) - j) 0) q
  rw [binE_const] at h
  rw [← h]; unfold A
  refine binE_congr (fun j _ => ?_) q
  rcases le_total j k with h | h
  · have : (j : ℝ) ≤ k := by exact_mod_cast h
    rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · have : (k : ℝ) ≤ j := by exact_mod_cast h
    rw [min_eq_right h, max_eq_right (by linarith)]; ring

section
variable (hk : 1 ≤ k) (hkn : k ≤ n)
include hk hkn

theorem share_mem : 0 < (k : ℝ) / n ∧ (k : ℝ) / n ≤ 1 ∧ (n : ℝ) * (k / n) = k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 := hk0.trans_le hkn'
  exact ⟨by positivity, (div_le_one hn0).2 hkn', by field_simp⟩

omit hkn in
theorem A_share : A n k (k / n) = k * (1 - shortfall n k) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [A_eq_short]; unfold shortfall; field_simp

theorem shortfall_nonneg : 0 ≤ shortfall n k := by
  obtain ⟨h0, h1, -⟩ := share_mem hk hkn
  exact div_nonneg (binE_nonneg (fun _ _ => le_max_right _ _) h0.le h1) (Nat.cast_nonneg _)

/-- `δ≤1/(2√k)`. -/
theorem shortfall_le : shortfall n k ≤ 1 / (2 * √k) := by
  obtain ⟨h0, h1, h2⟩ := share_mem hk hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := Real.sqrt_pos.2 hk0
  have hsq := Real.mul_self_sqrt hk0.le
  have e : binE n (fun j => max ((k : ℝ) - j) 0) (k / n) = binE n (fun j => |(j : ℝ) - n * (k / n)|) (k / n) / 2 := by
    have h3 := binE_const_mul n (1 / 2) (fun j => |(j : ℝ) - n * (k / n)| + ((k : ℝ) - j)) (k / n)
    rw [binE_add, binE_sub, binE_const, binE_id, h2, sub_self, add_zero] at h3
    rw [h2]
    refine Eq.trans ?_ (h3.trans (by ring))
    refine binE_congr (fun j _ => ?_) _
    rcases le_total ((k : ℝ) - j) 0 with h | h
    · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring
  have h3 := binE_abs_le n h0.le h1 hs
  unfold shortfall
  rw [e, div_le_div_iff₀ hk0 (by positivity)]
  have h4 : (n : ℝ) * (k / n) * (1 - k / n) / √k ≤ √k := by
    rw [div_le_iff₀ hs, hsq, h2]; nlinarith
  nlinarith

end

/-- `A(uq) ≥ u A(q)` for `0<u≤1`. -/
theorem A_scale {u : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hu0 : 0 < u) (hu1 : u ≤ 1) : u * A n k q ≤ A n k (u * q) := by
  have hd : ∀ z ∈ Set.Icc u 1, HasDerivAt (fun z => A n k (z * q) / z) (-(C n k (z * q)) / z ^ 2) z := fun z hz => by
    have hz0 : z ≠ 0 := (hu0.trans_le hz.1).ne'
    have h := ((hasDerivAt_A (n := n) (k := k) (z * q)).comp z ((hasDerivAt_id z).mul_const q)).div (hasDerivAt_id z) hz0
    refine h.congr_deriv ?_
    have := A_sub_C (n := n) (k := k) (z * q)
    simp only [id]
    congr 1
    simp only [Function.comp]
    linear_combination -this
  have hm : AntitoneOn (fun z => A n k (z * q) / z) (Set.Icc u 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => ?_) fun z hz => ?_
    all_goals rw [interior_Icc] at hz
    · exact (hd z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [(hd z ⟨hz.1.le, hz.2.le⟩).deriv]
      have hz0 := hu0.trans hz.1
      refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (C_nonneg (by positivity) ?_)) (sq_nonneg _)
      nlinarith [hz.2]
  have h := hm ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩ hu1
  beta_reduce at h
  rw [one_mul, div_one, le_div_iff₀ hu0] at h
  linarith

/-! ### The upper bound -/

section upper
variable (hk : 1 ≤ k) (hkn : k ≤ n) (h0 : 0 < a) (h1 : a < 1)
include hk hkn h0 h1

/-- The numerator of the bound at `(π,r)=(k/n,a)`: revenue is at most `ak(1+δ)`. -/
theorem stdNum_share : stdNum n k a (k / n * a) (k / n) ≤ k * a * (1 + shortfall n k) := by
  obtain ⟨p0, p1, p2⟩ := share_mem hk hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set p : ℝ := k / n
  have e1 : A n k (p * a) ≤ k * a := by
    refine (A_le_nq (by positivity) (by nlinarith)).trans (le_of_eq ?_); rw [← mul_assoc, p2]
  have e2 : (n : ℝ) * ∑ j ∈ range k, binP (n - 1) j p * max (a * gj n k j p - p * a) 0 = a * binE n (fun j => max ((k : ℝ) - j) 0) p := by
    unfold binE
    rw [← Finset.sum_subset (Finset.range_mono (show k ≤ n + 1 by omega)) fun j _ hj => ?_, Finset.mul_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      have hjk : (j : ℝ) < k := by exact_mod_cast hj
      have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hnj : (0 : ℝ) < n - j := by linarith
      have e : a * gj n k j p - p * a = a * (1 - p) * ((k - j) / (n - j)) := by unfold gj; ring
      beta_reduce
      rw [e, max_eq_left (mul_nonneg (mul_nonneg h0.le (by linarith)) (div_nonneg (by linarith) hnj.le)), max_eq_left (by linarith)]
      have hb : (n : ℝ) * binP (n - 1) j p * (1 - p) = (n - j) * binP n j p := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        unfold binP
        have h4 := Nat.choose_mul_succ_eq m j
        have h5 : (m.choose j : ℝ) * (m + 1) = (m + 1).choose j * ((m + 1 : ℕ) - j) := by
          rw [← Nat.cast_sub (by omega : j ≤ m + 1)]; exact_mod_cast h4
        rw [Nat.add_sub_cancel, show m + 1 - j = (m - j) + 1 by omega, pow_succ]
        push_cast at h5 ⊢
        linear_combination (p ^ j * (1 - p) ^ (m - j) * (1 - p)) * h5
      have : (n : ℝ) * (binP (n - 1) j p * (a * (1 - p) * ((k - j) / (n - j)))) = a * ((k - j) / (n - j)) * (n * binP (n - 1) j p * (1 - p)) := by ring
      rw [this, hb]; field_simp
    · have : (k : ℝ) ≤ j := by exact_mod_cast (by simpa using hj)
      beta_reduce
      rw [max_eq_right (by linarith), zero_mul]
  unfold stdNum
  rw [e2]
  have e3 : a * binE n (fun j => max ((k : ℝ) - j) 0) p = k * a * shortfall n k := by unfold shortfall; field_simp; rfl
  rw [e3]; linarith

/-- The denominator: the benchmark is at least `ak[1+(1-δ)log(1/a)]`. -/
theorem Wd_share : k * a * (1 + (1 - shortfall n k) * -Real.log a) ≤ Wd n k a (k / n * a) (k / n) := by
  obtain ⟨p0, p1, p2⟩ := share_mem hk hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := A_share (n := n) hk
  set p : ℝ := k / n
  have hF := isLaw_gap le_rfl h0 h1.le p0 p1
  haveI := hF.prob
  rw [← Bench_gap le_rfl h0 h1.le p0 p1 hkn (hk.trans hkn), Bench_eq hF h1.le hkn]
  have h2 : ∫ t in a..1, A n k p * a * t⁻¹ ≤ ∫ t in a..1, A n k (tail (gapLaw a p a) t) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo h1.le ?_ (intervalIntegrable_comp_tail _ continuous_A _ _) fun t ht => ?_
    · refine (intervalIntegral.intervalIntegrable_inv (fun z hz => ?_) continuousOn_id).const_mul _
      rw [uIcc_of_le h1.le] at hz; exact (h0.trans_le hz.1).ne'
    · have ht0 := h0.trans ht.1
      rw [tail_gap_high le_rfl h0 h1.le p0 p1 ht.1.le ht.2]
      have := A_scale (n := n) (k := k) p0.le p1 (div_pos h0 ht0) ((div_le_one ht0).2 ht.1.le)
      have e : a / t * p = p * a / t := by ring
      rw [e] at this
      refine le_trans (le_of_eq ?_) this; field_simp
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h0 one_pos, one_div, Real.log_inv, hs] at h2
  linarith

/-- The right side of (E-7). -/
theorem standard_share_le :
    ratio (standard n k a 1) ≤ (((1 + shortfall n k) / (1 + (1 - shortfall n k) * -Real.log a) : ℝ) : EReal) := by
  obtain ⟨p0, p1, p2⟩ := share_mem hk hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN := stdNum_share hk hkn h0 h1
  have hW := Wd_share hk hkn h0 h1
  have hA := A_share (n := n) hk
  have hδ := shortfall_nonneg hk hkn
  have hA0 := A_nonneg (n := n) (k := k) p0.le p1
  rw [hA] at hA0
  have hδ1 : 0 ≤ 1 - shortfall n k := nonneg_of_mul_nonneg_right hA0 hk0
  have hl := Real.log_neg h0 h1
  have hden : 0 < 1 + (1 - shortfall n k) * -Real.log a := by nlinarith
  have hW0 := (mul_pos (mul_pos hk0 h0) hden).trans_le hW
  have hlim : ratio (standard n k a 1) ≤ ((stdNum n k a (k / n * a) (k / n) / Wd n k a (k / n * a) (k / n) : ℝ) : EReal) := by
    have hc : ContinuousAt (fun s => stdNum n k a (k / n * s) (k / n) / Wd n k a (k / n * s) (k / n)) a := by
      refine ContinuousAt.div ?_ ?_ hW0.ne'
      · unfold stdNum
        have := continuous_A (n := n) (k := k)
        fun_prop
      · unfold Wd
        have c1 : ContinuousAt (fun s => I n k (k / n * s)) a :=
          ContinuousAt.comp (g := I n k) (hasDerivAt_I (mul_pos p0 h0)).continuousAt (by fun_prop)
        have c2 : ContinuousAt (fun s : ℝ => A n k (k / n * s)) a := (continuous_A.comp (by fun_prop)).continuousAt
        exact (c2.add continuousAt_const).add (ContinuousAt.mul (by fun_prop) (c1.sub continuousAt_const))
    refine ge_of_tendsto (((continuous_coe_real_ereal.tendsto _).comp hc.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))) ?_
    filter_upwards [Ioc_mem_nhdsGT h1] with s hs
    exact ratio_standard_le hk hkn h0 p0 p1 hs.1 hs.2
  refine hlim.trans (EReal.coe_le_coe_iff.2 ?_)
  rw [div_le_div_iff₀ hW0 hden]
  have h3 := mul_le_mul_of_nonneg_right hN hden.le
  have h4 := mul_le_mul_of_nonneg_left hW (show 0 ≤ 1 + shortfall n k by linarith)
  linarith

/-! ### The lower bound -/

/-- The left side of (E-7): no reserve with probability `1/(1+log(1/a))` and otherwise a reserve with the density `1/[(1+log(1/a))s]`. -/
theorem random_share_ge : ((1 / (1 - Real.log a) : ℝ) : EReal) ≤ ratio (randReserve n k a 1) := by
  have hl := Real.log_neg h0 h1
  set β : ℝ := 1 / (1 - Real.log a)
  have hβ : 0 < β := one_div_pos.2 (by linarith)
  have hii : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a 1 :=
    intervalIntegral.intervalIntegrable_inv (fun z hz => by rw [uIcc_of_le h1.le] at hz; exact (h0.trans_le hz.1).ne') continuousOn_id
  have habs : ∀ t ∈ Set.uIcc a 1, β * |t|⁻¹ = β * t⁻¹ := fun t ht => by
    rw [uIcc_of_le h1.le] at ht; rw [abs_of_pos (h0.trans_le ht.1)]
  have mg : Measurable fun t : ℝ => β * |t|⁻¹ := by fun_prop
  have ng : ∀ t : ℝ, 0 ≤ β * |t|⁻¹ := fun t => by positivity
  have ig : IntegrableOn (fun t : ℝ => β * |t|⁻¹) (Set.Ioo a 1) := by
    have h3 : IntegrableOn (fun t : ℝ => β * t⁻¹) (Set.Ioo a 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h1.le).1 (hii.const_mul β))
    exact h3.congr_fun (fun t ht => (habs t (by rw [uIcc_of_le h1.le]; exact ⟨ht.1.le, ht.2.le⟩)).symm) measurableSet_Ioo
  have hint : β + ∫ t in a..1, (β * |t|⁻¹ + 0) = 1 := by
    rw [intervalIntegral.integral_congr (g := fun t => β * t⁻¹) fun t ht => by simpa using habs t ht,
      intervalIntegral.integral_const_mul, integral_inv_of_pos h0 one_pos, one_div, Real.log_inv]
    have : (1 - Real.log a) ≠ 0 := by linarith
    simp only [β]; field_simp; ring
  set ℓ := Lottery.ofDensities h1.le β (fun t => β * |t|⁻¹) (fun _ => 0) hβ.le mg measurable_const ng (fun _ => le_rfl) ig (integrable_zero _ _ _) hint
  have H : ℓ.HasDensities β (fun t => β * |t|⁻¹) (fun _ => 0) := Lottery.ofDensities_has ..
  have hKP : ℓ.KP = 0 := by rw [H.eqP]; simp
  refine le_trans ?_ (le_iSup₂ (f := fun M (_ : M ∈ randReserve n k a 1) => worstRatio M)
    (lotteryAuction h0.le h1.le hkn ℓ).toMechanism ⟨h0.le, h1.le, hkn, ℓ, hKP, rfl⟩)
  rw [le_worstRatio_iff h0 hk hkn]
  refine iSup₂_le fun F hF => ?_
  haveI := hF.prob
  rw [loss_lottery h0.le h1.le hkn ℓ β hF, ← EReal.coe_zero, EReal.coe_le_coe_iff, lotLoss_reserve ℓ hKP, Bench_eq hF h1.le hkn]
  have hRm : Measurable (RV n k 1 F) := by
    unfold RV
    refine (measurable_id.mul (continuous_A.measurable.comp (measurable_wtail F))).add ?_
    have : (fun s => ∫ t in s..1, C n k (tail F t)) = fun s => -∫ t in (1 : ℝ)..s, C n k (tail F t) :=
      funext fun s => intervalIntegral.integral_symm _ _
    rw [this]
    exact (intervalIntegral.continuous_primitive (fun x y => intervalIntegrable_comp_tail F continuous_C x y) 1).neg.measurable
  rw [H.integral_KV hRm (integrable_RV ℓ)]
  have hC : ∀ s ≤ 1, 0 ≤ ∫ t in s..1, C n k (tail F t) := fun s hs =>
    intervalIntegral.integral_nonneg hs fun t _ => C_nonneg (tail_mem F t).1 (tail_mem F t).2
  have hR0 : (k : ℝ) * a ≤ RV n k 1 F a := by
    unfold RV; rw [wtail_eq_one_of_le hF le_rfl, A_one hkn]; linarith [hC a h1.le]
  have hRs : β * ∫ t in a..1, A n k (tail F t) ≤ ∫ t in Ioo a 1, RV n k 1 F t * (β * |t|⁻¹) := by
    have i1 : IntervalIntegrable (fun t => A n k (tail F t)) volume a 1 := intervalIntegrable_comp_tail F continuous_A _ _
    have i2 : IntegrableOn (fun t => RV n k 1 F t * (β * |t|⁻¹)) (Set.Ioo a 1) := by
      refine Integrable.bdd_mul (c := (k : ℝ) + k) ig hRm.aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
      have ht0 := h0.trans ht.1
      have b1 := A_nonneg (n := n) (k := k) (wtail_mem F t).1 (wtail_mem F t).2
      have b2 := A_le (n := n) (k := k) (wtail_mem F t).1 (wtail_mem F t).2
      have b3 : ∫ u in t..1, C n k (tail F u) ≤ ∫ u in t..1, (k : ℝ) :=
        intervalIntegral.integral_mono_on ht.2.le (intervalIntegrable_comp_tail F continuous_C _ _) intervalIntegrable_const
          fun u _ => (le_of_sub_nonneg (by
            rw [A_sub_C]
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_mem F u).1) (D_nonneg (tail_mem F u).1 (tail_mem F u).2))).trans
              (A_le (tail_mem F u).1 (tail_mem F u).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at b3
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      unfold RV
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg ht0.le b1) (hC t ht.2.le))]
      refine add_le_add ((mul_le_mul ht.2.le b2 b1 zero_le_one).trans (by linarith)) (b3.trans ?_)
      nlinarith
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioo_of_le h1.le).1 (i1.const_mul β)) i2 measurableSet_Ioo
      fun t ht => ?_
    have ht0 := h0.trans ht.1
    have b1 : A n k (tail F t) ≤ A n k (wtail F t) :=
      A_monotoneOn hk (tail_mem F t) (wtail_mem F t) (tail_le_wtail F t)
    have b2 : t * A n k (tail F t) ≤ RV n k 1 F t := by
      unfold RV; linarith [hC t ht.2.le, mul_le_mul_of_nonneg_left b1 ht0.le]
    calc β * A n k (tail F t) = t * A n k (tail F t) * (β * |t|⁻¹) := by rw [abs_of_pos ht0]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right b2 (ng t)
  have e : ∫ t in Ioo a 1, β * |t|⁻¹ * RV n k 1 F t = ∫ t in Ioo a 1, RV n k 1 F t * (β * |t|⁻¹) :=
    integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hR0 hβ.le]

/-- **Equation (E-7) of Appendix E.3**, for every `1≤k≤n` and `0<a<1`, with `δ=E[(k-Y)⁺]/k≤1/(2√k)` and `Y ~ Bin(n,k/n)`. -/
theorem large_bounds :
    ((1 / (1 + Real.log (1 / a)) : ℝ) : EReal) ≤ ratio (randReserve n k a 1) ∧
    ratio (randReserve n k a 1) ≤ ratio (standard n k a 1) ∧
    ratio (standard n k a 1) ≤ (((1 + shortfall n k) / (1 + (1 - shortfall n k) * Real.log (1 / a)) : ℝ) : EReal) ∧
    0 ≤ shortfall n k ∧ shortfall n k ≤ 1 / (2 * √k) := by
  have e : Real.log (1 / a) = -Real.log a := by rw [one_div, Real.log_inv]
  rw [e]
  refine ⟨?_, ratio_mono (randReserve_subset hk), standard_share_le hk hkn h0 h1, shortfall_nonneg hk hkn, shortfall_le hk hkn⟩
  have := random_share_ge hk hkn h0 h1
  rwa [sub_eq_add_neg] at this

end upper

/-- **Proposition 7(i).** If the number of units grows without bound, whatever `n≥k` does, then the ratios of the best random
reserve and of the best standard mechanism both converge to `1/(1+log(1/a))`. -/
theorem proposition7_i (h0 : 0 < a) (h1 : a < 1) (n k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) (hkn : ∀ i, k i ≤ n i)
    (hlim : Tendsto k atTop atTop) :
    Tendsto (fun i => ratio (randReserve (n i) (k i) a 1)) atTop (𝓝 ((1 / (1 + Real.log (1 / a)) : ℝ) : EReal)) ∧
    Tendsto (fun i => ratio (standard (n i) (k i) a 1)) atTop (𝓝 ((1 / (1 + Real.log (1 / a)) : ℝ) : EReal)) := by
  have hB := fun i => large_bounds (hk i) (hkn i) h0 h1
  have hl : 0 < Real.log (1 / a) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ h0 |>.2 h1)
  have hδ : Tendsto (fun i => shortfall (n i) (k i)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => (hB i).2.2.2.1) (fun i => (hB i).2.2.2.2) ?_
    have : Tendsto (fun i => 2 * √(k i : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hlim)).const_mul_atTop two_pos
    simpa only [one_div] using this.inv_tendsto_atTop
  have hU : Tendsto (fun i => (((1 + shortfall (n i) (k i)) / (1 + (1 - shortfall (n i) (k i)) * Real.log (1 / a)) : ℝ) : EReal))
      atTop (𝓝 ((1 / (1 + Real.log (1 / a)) : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have h3 := (hδ.const_add 1).div (((hδ.const_sub 1).mul_const (Real.log (1 / a))).const_add 1) (by simp only [sub_zero, one_mul]; positivity)
    simpa using h3
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun i => (hB i).1) (fun i => (hB i).2.1.trans (hB i).2.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun i => (hB i).1.trans (hB i).2.1) (fun i => (hB i).2.2.1)⟩

end RMUA
