import RobustMultiUnitAuctions.PropositionB1

/-!
# A finite lottery (from an earlier version of the paper)
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b x c lam s s' : ℝ}

/-! ### Lowering a threshold -/

theorem bfun_step (hkn : k ≤ n) {j : ℕ} (hj : j < n) : bfun n k j ≤ bfun n k (j + 1) := by
  have hnk : (0 : ℝ) ≤ (n : ℝ) - k := by have : (k : ℝ) ≤ n := by exact_mod_cast hkn
                                         linarith
  have hjn : (0 : ℝ) < (n : ℝ) - j := by have : (j : ℝ) < n := by exact_mod_cast hj
                                         linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold bfun
  by_cases h1 : j + 1 ≤ k
  · rw [if_pos (by omega), if_pos h1]
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg hnk hjn.le, mul_nonneg hnk hj0]
  · rw [if_neg h1]
    split_ifs with h2
    · have : j = k := by omega
      subst this
      rw [div_le_iff₀ (by linarith)]; nlinarith
    · exact le_rfl

theorem bfun_mono (hkn : k ≤ n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : bfun n k i ≤ bfun n k j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (bfun_step hkn (by omega))

theorem bfun_mem (hkn : k ≤ n) {j : ℕ} (hj : j ≤ n) : bfun n k j ∈ Set.Icc (0 : ℝ) k := by
  constructor
  · have : bfun n k 0 = 0 := by simp [bfun]
    rw [← this]; exact bfun_mono hkn (Nat.zero_le _) hj
  · refine (bfun_mono hkn hj le_rfl).trans ?_
    unfold bfun; split_ifs with h
    · have : k = n := by omega
      subst this; simp
    · exact le_rfl

/-- **Lowering a reserve** from `s` to `s'` loses at most `k(s-s')` at every profile and priority. -/
theorem vick_lower (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hs' : s' ∈ Set.Icc a b) (hle : s' ≤ s) (hkn : k ≤ n)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ box n a b) :
    ∑ i, critPay a b (vickWins k s π) v i - ∑ i, critPay a b (vickWins k s' π) v i ≤ k * (s - s') := by
  classical
  rw [vick_revenue ha hs hkn π hv, vick_revenue ha hs' hkn π hv]
  have h1 : cnt (Ici s) v ≤ cnt (Ici s') v := by
    unfold cnt
    exact Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ici] at hj ⊢; exact hle.trans hj
  have h2 : ((min (cnt (Ici s) v) k : ℕ) : ℝ) ≤ ((min (cnt (Ici s') v) k : ℕ) : ℝ) := by
    exact_mod_cast min_le_min_right k h1
  have h3 : ((min (cnt (Ici s) v) k : ℕ) : ℝ) ≤ k := by exact_mod_cast min_le_right _ _
  have h4 : max (ordStat v (k + 1) - s) 0 ≤ max (ordStat v (k + 1) - s') 0 := max_le_max (by linarith) le_rfl
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) k)
  have h6 := mul_le_mul_of_nonneg_left h2 (ha.trans hs'.1)
  have h7 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hle)
  linarith

/-- **Lowering a pooling threshold** loses at most `k(s-s')` at every profile, in expectation over
priorities. -/
theorem pool_lower (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hs' : s' ∈ Set.Icc a b) (hle : s' ≤ s) (hkn : k ≤ n)
    {v : Fin n → ℝ} (hv : v ∈ box n a b) :
    (∑ π : Equiv.Perm (Fin n), ∑ i, critPay a b (poolWins k s π) v i) / n.factorial -
      (∑ π : Equiv.Perm (Fin n), ∑ i, critPay a b (poolWins k s' π) v i) / n.factorial ≤ k * (s - s') := by
  classical
  rw [pool_revenue ha hs hkn hv, pool_revenue ha hs' hkn hv]
  have h1 : cnt (Ici s) v ≤ cnt (Ici s') v := by
    unfold cnt
    exact Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ici] at hj ⊢; exact hle.trans hj
  have hn : cnt (Ici s') v ≤ n := by simpa using cnt_le (Ici s') v
  have h2 := bfun_mono hkn h1 hn
  have h3 := (bfun_mem hkn (h1.trans hn)).2
  have h4 : max (ordStat v (k + 1) - s) 0 ≤ max (ordStat v (k + 1) - s') 0 := max_le_max (by linarith) le_rfl
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) k)
  have h6 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hs'.1)
  have h7 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hle)
  linarith

theorem AP_mono (hk : 1 ≤ k) (hkn : k < n) : MonotoneOn (AP n k) (Set.Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_AP.continuousOn
    (fun q _ => (hasDerivAt_AP' q).differentiableAt.differentiableWithinAt) fun q hq => by
      rw [(hasDerivAt_AP' q).deriv]; exact dAP_nonneg hk hkn (interior_subset hq)

theorem revenue_lower (hk : 1 ≤ k) (hkn : k < n) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hs0 : 0 ≤ s') (has : a ≤ s') (hle : s' ≤ s) :
    RV n k 1 F s ≤ RV n k 1 F s' + k * (s - s') ∧ RP n k a 1 F s ≤ RP n k a 1 F s' + k * (s - s') := by
  have hw : wtail F s ≤ wtail F s' := measureReal_mono (Ici_subset_Ici.2 hle)
  have hm : ∀ t, wtail F t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hii := fun p q => intervalIntegrable_comp_tail F (continuous_C (n := n) (k := k)) p q
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hii s' s) (hii s 1)
  have h2 : 0 ≤ ∫ t in s'..s, C n k (tail F t) :=
    intervalIntegral.integral_nonneg hle fun t _ => C_nonneg (tail_mem F t).1 (tail_mem F t).2
  have a1 := (A_strictMonoOn (n := n) hk (by omega)).monotoneOn (hm s) (hm s') hw
  have a2 : A n k (wtail F s) ≤ k := by
    rw [← A_one (n := n) (k := k) hkn.le]
    exact (A_strictMonoOn (n := n) hk (by omega)).monotoneOn (hm s) ⟨zero_le_one, le_rfl⟩ (hm s).2
  have b1 := AP_mono (n := n) hk hkn (hm s) (hm s') hw
  have b2 : AP n k (wtail F s) ≤ k := by
    rw [← AP_one (n := n) (k := k) hkn]
    exact AP_mono (n := n) hk hkn (hm s) ⟨zero_le_one, le_rfl⟩ (hm s).2
  have c1 := mul_le_mul_of_nonneg_left a1 hs0
  have c2 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hle)
  have c3 := mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 has)
  have c4 := mul_le_mul_of_nonneg_left b2 (sub_nonneg.2 hle)
  unfold RV RP
  constructor <;> linarith

/-- Rounding upward can lose an entire sale at an atom. -/
theorem round_up_loses (hkn : k ≤ n) (hs : s < s') (hs' : s' ≤ 1) :
    RV n k 1 (Measure.dirac s) s = s * k ∧ RV n k 1 (Measure.dirac s) s' = 0 := by
  have h0 : ∀ t, s ≤ t → tail (Measure.dirac s) t = 0 := fun t ht => by
    unfold tail; rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]; simp [ht]
  have hint : ∀ t, s ≤ t → t ≤ 1 → ∫ z in t..1, C n k (tail (Measure.dirac s) z) = 0 := fun t h1 h2 => by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro z hz
      rw [Set.uIcc_of_le h2] at hz
      beta_reduce; rw [h0 z (h1.trans hz.1), C_zero]
  have w1 : wtail (Measure.dirac s) s = 1 := by
    unfold wtail; rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]; simp
  have w2 : wtail (Measure.dirac s) s' = 0 := by
    unfold wtail; rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]; simp [hs]
  unfold RV
  rw [hint s le_rfl (hs.le.trans hs'), hint s' hs.le hs', w1, w2, A_one hkn, A_zero]
  simp

/-! ### Rounding the thresholds of a lottery -/

/-- Replace each threshold `s` by `φ_V(s)` or `φ_P(s)`. -/
noncomputable def Lottery.round (ℓ : Lottery a 1) (φV φP : ℝ → ℝ) (mV : Measurable φV) (mP : Measurable φP)
    (hV : ∀ s ∈ Set.Icc a 1, φV s ∈ Set.Icc a 1) (hP : ∀ s ∈ Set.Icc a 1, φP s ∈ Set.Icc a 1) : Lottery a 1 where
  KV := ℓ.KV.map φV
  KP := ℓ.KP.map φP
  prob := ⟨by
    rw [Measure.add_apply, Measure.map_apply mV MeasurableSet.univ, Measure.map_apply mP MeasurableSet.univ,
      Set.preimage_univ, Set.preimage_univ, ← Measure.add_apply]; exact measure_univ⟩
  supp := by
    rw [Measure.add_apply, Measure.map_apply mV measurableSet_Icc.compl, Measure.map_apply mP measurableSet_Icc.compl,
      add_eq_zero]
    exact ⟨measure_mono_null (fun s hs hs' => hs (hV s hs')) (ae_iff.1 ℓ.suppV),
      measure_mono_null (fun s hs hs' => hs (hP s hs')) (ae_iff.1 ℓ.suppP)⟩

section
variable (ℓ : Lottery a 1) {φV φP : ℝ → ℝ} (mV : Measurable φV) (mP : Measurable φP)
  (hV : ∀ s ∈ Set.Icc a 1, φV s ∈ Set.Icc a 1) (hP : ∀ s ∈ Set.Icc a 1, φP s ∈ Set.Icc a 1)

theorem integrable_gap {K : Measure ℝ} [IsFiniteMeasure K] (hK : ∀ᵐ s ∂K, s ∈ Set.Icc a 1) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (h : ∀ s ∈ Set.Icc a 1, φ s ∈ Set.Icc a 1) : Integrable (fun s => s - φ s) K := by
  refine Integrable.of_bound (C := 1 - a) (measurable_id.sub hφ).aestronglyMeasurable (hK.mono fun s hs => ?_)
  have := h s hs
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2, this.1, this.2]

/-- Lowering thresholds raises the loss by at most `k` times the expected reduction. -/
theorem lotLoss_round (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 ≤ a) (lV : ∀ᵐ s ∂ℓ.KV, φV s ≤ s) (lP : ∀ᵐ s ∂ℓ.KP, φP s ≤ s)
    (F : Measure ℝ) [IsProbabilityMeasure F] :
    lotLoss n k a 1 lam (ℓ.round φV φP mV mP hV hP) F ≤ lotLoss n k a 1 lam ℓ F +
      k * (∫ s, (s - φV s) ∂ℓ.KV + ∫ s, (s - φP s) ∂ℓ.KP) := by
  obtain ⟨a1, a2⟩ := integrable_RV' (n := n) (k := k) ℓ (F := F)
  obtain ⟨b1, b2⟩ := integrable_RV' (n := n) (k := k) (ℓ.round φV φP mV mP hV hP) (F := F)
  have g1 := integrable_gap ℓ.suppV mV hV
  have g2 := integrable_gap ℓ.suppP mP hP
  have e1 : ∫ s, RV n k 1 F s ∂(ℓ.round φV φP mV mP hV hP).KV = ∫ s, RV n k 1 F (φV s) ∂ℓ.KV :=
    integral_map mV.aemeasurable b1.aestronglyMeasurable
  have e2 : ∫ s, RP n k a 1 F s ∂(ℓ.round φV φP mV mP hV hP).KP = ∫ s, RP n k a 1 F (φP s) ∂ℓ.KP :=
    integral_map mP.aemeasurable b2.aestronglyMeasurable
  have i1 : Integrable (fun s => RV n k 1 F (φV s)) ℓ.KV := b1.comp_measurable mV
  have i2 : Integrable (fun s => RP n k a 1 F (φP s)) ℓ.KP := b2.comp_measurable mP
  have h1 : ∫ s, RV n k 1 F s ∂ℓ.KV ≤ ∫ s, (RV n k 1 F (φV s) + k * (s - φV s)) ∂ℓ.KV := by
    refine integral_mono_ae a1 (i1.add (g1.const_mul _)) ?_
    filter_upwards [ℓ.suppV, lV] with s hs hl
    exact (revenue_lower hk hkn F (ha0.trans (hV s hs).1) (hV s hs).1 hl).1
  have h2 : ∫ s, RP n k a 1 F s ∂ℓ.KP ≤ ∫ s, (RP n k a 1 F (φP s) + k * (s - φP s)) ∂ℓ.KP := by
    refine integral_mono_ae a2 (i2.add (g2.const_mul _)) ?_
    filter_upwards [ℓ.suppP, lP] with s hs hl
    exact (revenue_lower hk hkn F (ha0.trans (hP s hs).1) (hP s hs).1 hl).2
  rw [integral_add i1 (g1.const_mul _), integral_const_mul] at h1
  rw [integral_add i2 (g2.const_mul _), integral_const_mul] at h2
  unfold lotLoss
  rw [e1, e2]; linarith

/-- Rounding every price down by at most `ε` adds at most `kε` to the loss. -/
theorem lotLoss_round_eps (hk : 1 ≤ k) (hkn : k < n) (ha0 : 0 ≤ a) {ε : ℝ}
    (lV : ∀ᵐ s ∂ℓ.KV, φV s ≤ s ∧ s - φV s ≤ ε) (lP : ∀ᵐ s ∂ℓ.KP, φP s ≤ s ∧ s - φP s ≤ ε)
    (F : Measure ℝ) [IsProbabilityMeasure F] :
    lotLoss n k a 1 lam (ℓ.round φV φP mV mP hV hP) F ≤ lotLoss n k a 1 lam ℓ F + k * ε := by
  refine (lotLoss_round ℓ mV mP hV hP hk hkn ha0 (lV.mono fun _ h => h.1) (lP.mono fun _ h => h.1) F).trans ?_
  have h1 := integral_mono_ae (integrable_gap ℓ.suppV mV hV) (integrable_const ε) (lV.mono fun _ h => h.2)
  have h2 := integral_mono_ae (integrable_gap ℓ.suppP mP hP) (integrable_const ε) (lP.mono fun _ h => h.2)
  have hmass : ℓ.KV.real Set.univ + ℓ.KP.real Set.univ = 1 := by
    rw [← measureReal_add_apply]; exact probReal_univ
  rw [integral_const, smul_eq_mul] at h1 h2
  have h3 : ∫ s, (s - φV s) ∂ℓ.KV + ∫ s, (s - φP s) ∂ℓ.KP ≤ ε := by
    calc _ ≤ ℓ.KV.real Set.univ * ε + ℓ.KP.real Set.univ * ε := add_le_add h1 h2
      _ = ε := by rw [← add_mul, hmass, one_mul]
  have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) k)
  linarith

end

/-! ### The finite lottery -/

/-- The grid point just below `s`. -/
noncomputable def gridDown (t : ℕ → ℝ) (u : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  (Finset.range (m + 1)).sup' ⟨0, by simp⟩ fun j => if t j < s then t j else u

theorem gridDown_mono {t : ℕ → ℝ} {u : ℝ} (hu : ∀ j, u ≤ t j) (m : ℕ) : Monotone (gridDown t u m) := by
  intro s s' h
  unfold gridDown
  refine Finset.sup'_le _ _ fun j hj => le_trans ?_ (Finset.le_sup' (fun j => if t j < s' then t j else u) hj)
  beta_reduce
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans_le h) h2
  · exact hu j
  · exact le_rfl

/-- The finite lottery with `m+1` quantile cells; see `finite_lottery`. -/
theorem finite_lottery_succ (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) (m : ℕ) :
    ∃ (ℓ : Lottery a 1) (C : Finset (Bool × ℝ)), C.card ≤ (m + 1) + 1 ∧ (∀ z ∈ C, z.2 ∈ Set.Icc (uOpt n k lam a) 1) ∧
      (∀ᵐ z ∂ℓ.coinLaw, z ∈ C) ∧ (lotteryAuction ha0 ha1.le hkn.le ℓ : CoinMechanism n k a 1).ExPostTruthful ∧
      (∀ F ∈ Laws a 1, loss lam (lotteryAuction ha0 ha1.le hkn.le ℓ).toMechanism F ≤
        ((Vopt n k lam a + k * (1 - uOpt n k lam a) / (m + 1) : ℝ) : EReal)) ∧
      ∀ (ε : ℝ) (φV φP : ℝ → ℝ) (mV : Measurable φV) (mP : Measurable φP)
        (hV : ∀ s ∈ Set.Icc a 1, φV s ∈ Set.Icc a 1) (hP : ∀ s ∈ Set.Icc a 1, φP s ∈ Set.Icc a 1),
        (∀ s, (false, s) ∈ C → φV s ≤ s ∧ s - φV s ≤ ε) → (∀ s, (true, s) ∈ C → φP s ≤ s ∧ s - φP s ≤ ε) →
        ∀ F ∈ Laws a 1, loss lam (lotteryAuction ha0 ha1.le hkn.le (ℓ.round φV φP mV mP hV hP)).toMechanism F ≤
          ((Vopt n k lam a + k * (1 - uOpt n k lam a) / (m + 1) + k * ε : ℝ) : EReal) := by
  classical
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hu : erU (xOpt n k lam a) (cOpt n k lam a) = uOpt n k lam a := erU_table hk hkn hlam
  rw [← hu]
  set x := xOpt n k lam a
  set c := cOpt n k lam a
  set u := erU x c
  have hu1 : u < 1 := H.u_lt_one
  have hau : a ≤ u := H.ha
  set S := Set.Ioo (erU x c) 1 ∩ {t | Delta n k lam x ≥ lam * Gam n k (qs x c t)}
  have hS : FormatRule n k lam x c S := formatRule_ge H
  have hSlow : ∀ s ∈ S, ∀ t ∈ Set.Ioo u 1, t ≤ s → t ∈ S := fun s hs t ht hts => by
    have h1 := H.cmp_strictMonoOn.monotoneOn ht hs.1 hts
    have h2 : Delta n k lam x ≥ lam * Gam n k (qs x c s) := hs.2
    refine ⟨ht, ?_⟩
    change Delta n k lam x ≥ lam * Gam n k (qs x c t)
    simp only at h1; linarith
  -- the switch
  obtain ⟨τ, hτ, hτV, hτP⟩ : ∃ τ ∈ Set.Icc u 1, (∀ s ∈ S, s ≤ τ) ∧ ∀ s ∈ Set.Ioo u 1, s ∉ S → τ ≤ s := by
    by_cases hne : S.Nonempty
    · have hb : BddAbove S := ⟨1, fun s hs => hs.1.2.le⟩
      obtain ⟨s0, hs0⟩ := hne
      refine ⟨sSup S, ⟨hs0.1.1.le.trans (le_csSup hb hs0), csSup_le ⟨s0, hs0⟩ fun s hs => hs.1.2.le⟩,
        fun s hs => le_csSup hb hs, fun s hs hsS => csSup_le ⟨s0, hs0⟩ fun z hz => ?_⟩
      by_contra h
      exact hsS (hSlow z hz s hs (not_le.1 h).le)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨u, ⟨le_rfl, hu1.le⟩, fun s hs => by rw [hne] at hs; exact absurd hs (Set.notMem_empty s), fun s hs _ => hs.1.le⟩
  set ℓ₀ := thrLottery H hS
  have hm : (0 : ℝ) < m + 1 := by positivity
  -- quantile grid
  have hgrid : ∀ j : ℕ, ∃ t ∈ Set.Icc u 1, (j ≤ m + 1 → Gthr n k lam x c t = j / (m + 1)) ∧
      (j = 0 → t = u) ∧ (j = m + 1 → t = 1) := by
    intro j
    by_cases h0 : j = 0
    · exact ⟨u, ⟨le_rfl, hu1.le⟩, fun _ => by rw [H.Gthr_u, h0]; simp, fun _ => rfl, fun h => by omega⟩
    by_cases h1 : j = m + 1
    · refine ⟨1, ⟨hu1.le, le_rfl⟩, fun _ => ?_, fun h => by omega, fun _ => rfl⟩
      rw [H.Gthr_one, h1]; push_cast; rw [div_self hm.ne']
    by_cases h2 : j ≤ m + 1
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc hu1.le H.continuousOn_Gthr
        (show (j : ℝ) / (m + 1) ∈ Set.Icc (Gthr n k lam x c u) (Gthr n k lam x c 1) by
          rw [H.Gthr_u, H.Gthr_one]
          exact ⟨by positivity, (div_le_one hm).2 (by exact_mod_cast h2)⟩)
      exact ⟨t, ht, fun _ => e, fun h => absurd h h0, fun h => absurd h h1⟩
    · exact ⟨1, ⟨hu1.le, le_rfl⟩, fun h => absurd h h2, fun h => absurd h h0, fun _ => rfl⟩
  choose t ht htG ht0 ht1 using hgrid
  have hcdf : ∀ s ∈ Set.Icc u 1, ℓ₀.cdf s = Gthr n k lam x c s := fun s hs => by
    rcases hs.2.eq_or_lt with h | h
    · rw [h, H.Gthr_one]; exact ℓ₀.cdf_one
    · exact H.cdf_eq_Gthr hS ⟨hs.1, h⟩
  have hstep : ∀ j ≤ m, t j < t (j + 1) := fun j hj => by
    by_contra h
    have h1 := ℓ₀.cdf_mono (not_lt.1 h)
    rw [hcdf _ (ht _), hcdf _ (ht _), htG _ (by omega), htG _ (by omega), div_le_div_iff_of_pos_right hm] at h1
    push_cast at h1; linarith
  set φ := gridDown t u m
  have hφm : Measurable φ := (gridDown_mono (fun j => (ht j).1) m).measurable
  have hφval : ∀ s, ∃ j ≤ m, φ s = t j ∧ (t j < s ∨ t j = u) := fun s => by
    obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (m + 1)) ⟨0, by simp⟩
      fun j => if t j < s then t j else u
    rw [Finset.mem_range] at hj
    have e' : φ s = if t j < s then t j else u := e
    split_ifs at e' with h
    · exact ⟨j, by omega, e', Or.inl h⟩
    · exact ⟨0, by omega, by rw [e', ht0 0 rfl], Or.inr (ht0 0 rfl)⟩
  have hφIcc : ∀ s, φ s ∈ Set.Icc u 1 := fun s => by
    obtain ⟨j, -, e, -⟩ := hφval s; rw [e]; exact ht j
  have hφle : ∀ s, u ≤ s → φ s ≤ s := fun s hs => by
    obtain ⟨j, -, e, h⟩ := hφval s
    rw [e]; rcases h with h | h
    · exact h.le
    · rw [h]; exact hs
  have hφge : ∀ s, ∀ j ≤ m, t j < s → t j ≤ φ s := fun s j hj h => by
    have := Finset.le_sup' (fun j => if t j < s then t j else u) (Finset.mem_range.2 (by omega : j < m + 1))
    simp only [if_pos h] at this; exact this
  set φP := fun s => max (φ s) τ
  have hφPm : Measurable φP := hφm.max measurable_const
  have dd : ∀ y ∈ Set.Icc u 1, y ∈ Set.Icc a 1 := fun y hy => ⟨hau.trans hy.1, hy.2⟩
  have hφPI : ∀ s, φP s ∈ Set.Icc u 1 := fun s =>
    ⟨(hφIcc s).1.trans (le_max_left _ _), max_le (hφIcc s).2 hτ.2⟩
  set ℓ := ℓ₀.round φ φP hφm hφPm (fun s _ => dd _ (hφIcc s)) (fun s _ => dd _ (hφPI s))
  have aeV := H.ae_KV hS
  have aeP := H.ae_KP hS
  set C : Finset (Bool × ℝ) :=
    insert (true, τ) ((Finset.range (m + 1)).image fun j => (decide (τ < t j), t j))
  have hCcard : C.card ≤ (m + 1) + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact Finset.card_image_le.trans (by simp)
  have hCV : ∀ᵐ s ∂ℓ.KV, (false, s) ∈ C := by
    change ∀ᵐ s ∂(ℓ₀.KV.map φ), _
    refine (ae_map_iff hφm.aemeasurable ((measurable_const.prodMk measurable_id) C.measurableSet)).2 ?_
    filter_upwards [aeV] with s hs
    obtain ⟨j, hj, e, -⟩ := hφval s
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩)
    have : ¬ τ < t j := not_lt.2 (by rw [← e]; exact (hφle s hs.1.1.le).trans (hτV s hs.2))
    simp [this, e]
  have hCP : ∀ᵐ s ∂ℓ.KP, (true, s) ∈ C := by
    change ∀ᵐ s ∂(ℓ₀.KP.map φP), _
    refine (ae_map_iff hφPm.aemeasurable ((measurable_const.prodMk measurable_id) C.measurableSet)).2 ?_
    filter_upwards [aeP] with s hs
    obtain ⟨j, hj, e, -⟩ := hφval s
    by_cases h : τ < t j
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩)
      simp only [φP, e, max_eq_left h.le, h, decide_true, id]
    · simp only [φP, e, max_eq_right (not_lt.1 h)]
      exact Finset.mem_insert_self _ _
  have hbound : ∀ F ∈ Laws a 1, lotLoss n k a 1 lam ℓ F ≤ Vopt n k lam a + k * (1 - u) / (m + 1) := by
    intro F hF
    haveI := hF.prob
    have h1 := lotLoss_round (lam := lam) ℓ₀ hφm hφPm (fun s _ => dd _ (hφIcc s)) (fun s _ => dd _ (hφPI s)) hk hkn ha0
      (aeV.mono fun s hs => hφle s hs.1.1.le)
      (aeP.mono fun s hs => max_le (hφle s hs.1.1.le) (hτP s hs.1 hs.2)) F
    have h2 : lotLoss n k a 1 lam ℓ₀ F ≤ Vopt n k lam a := by
      have := (H.worst hS hF).1
      rw [H.lotLoss_star hS] at this; exact this
    have g1 : Integrable (fun s => s - φ s) ℓ₀.KV := integrable_gap ℓ₀.suppV hφm fun s _ => dd _ (hφIcc s)
    have g2 : Integrable (fun s => s - φ s) ℓ₀.KP := integrable_gap ℓ₀.suppP hφm fun s _ => dd _ (hφIcc s)
    have g3 : Integrable (fun s => s - φP s) ℓ₀.KP := integrable_gap ℓ₀.suppP hφPm fun s _ => dd _ (hφPI s)
    have h3 : ∫ s, (s - φP s) ∂ℓ₀.KP ≤ ∫ s, (s - φ s) ∂ℓ₀.KP :=
      integral_mono g3 g2 fun s => sub_le_sub_left (le_max_left _ _) s
    have h4 : ∫ s, (s - φ s) ∂ℓ₀.KV + ∫ s, (s - φ s) ∂ℓ₀.KP = ∫ s, (s - φ s) ∂(ℓ₀.KV + ℓ₀.KP) :=
      (integral_add_measure g1 g2).symm
    set K := ℓ₀.KV + ℓ₀.KP
    have hcell : ∀ j ≤ m, K.real (Set.Ioc (t j) (t (j + 1))) = 1 / (m + 1) := fun j hj => by
      have e1 : Set.Ioc (t j) (t (j + 1)) = Set.Iic (t (j + 1)) \ Set.Iic (t j) := by
        ext z; simp only [Set.mem_Ioc, Set.mem_diff, Set.mem_Iic, not_le]; tauto
      rw [e1, measureReal_diff (Set.Iic_subset_Iic.2 (hstep j hj).le) measurableSet_Iic]
      change ℓ₀.cdf _ - ℓ₀.cdf _ = _
      rw [hcdf _ (ht _), hcdf _ (ht _), htG _ (by omega), htG _ (by omega)]; push_cast; ring
    have h5 : ∫ s, (s - φ s) ∂K ≤ ∫ s, ∑ j ∈ Finset.range (m + 1),
        (Set.Ioc (t j) (t (j + 1))).indicator (fun _ => t (j + 1) - t j) s ∂K := by
      refine integral_mono_ae (g1.add_measure g2) (integrable_finset_sum _ fun j _ =>
        (integrable_const _).indicator measurableSet_Ioc) ?_
      have hK : ∀ᵐ s ∂K, s ∈ Set.Ioo u 1 := ae_add_measure_iff.2 ⟨aeV.mono fun s h => h.1, aeP.mono fun s h => h.1⟩
      filter_upwards [hK] with s hs
      -- find the cell of `s`
      have hex : ∃ j, s ≤ t (j + 1) := ⟨m, by rw [ht1 (m + 1) rfl]; exact hs.2.le⟩
      set j := Nat.find hex
      have hj1 : s ≤ t (j + 1) := Nat.find_spec hex
      have hjm : j ≤ m := Nat.find_min' hex (by rw [ht1 (m + 1) rfl]; exact hs.2.le)
      have hj2 : t j < s := by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h, ht0 0 rfl]; exact hs.1
        · have := Nat.find_min hex (m := j - 1) (by omega)
          rwa [not_le, Nat.sub_add_cancel h] at this
      have h6 : s - φ s ≤ t (j + 1) - t j := by linarith [hφge s j hjm hj2]
      refine h6.trans ?_
      have h7 := Finset.single_le_sum (f := fun j => (Set.Ioc (t j) (t (j + 1))).indicator (fun _ => t (j + 1) - t j) s)
        (fun i hi => Set.indicator_nonneg (fun _ _ => (sub_pos.2 (hstep i (by
          rw [Finset.mem_range] at hi; omega))).le) s) (Finset.mem_range.2 (by omega : j < m + 1))
      beta_reduce at h7
      rwa [Set.indicator_of_mem (show s ∈ Set.Ioc (t j) (t (j + 1)) from ⟨hj2, hj1⟩)] at h7
    rw [integral_finset_sum _ fun j _ => (integrable_const _).indicator measurableSet_Ioc] at h5
    have h6 : ∑ j ∈ Finset.range (m + 1), ∫ s, (Set.Ioc (t j) (t (j + 1))).indicator (fun _ => t (j + 1) - t j) s ∂K =
        (1 - u) / (m + 1) := by
      have : ∀ j ∈ Finset.range (m + 1), ∫ s, (Set.Ioc (t j) (t (j + 1))).indicator (fun _ => t (j + 1) - t j) s ∂K =
          1 / (m + 1) * (t (j + 1) - t j) := fun j hj => by
        rw [Finset.mem_range] at hj
        rw [integral_indicator_const _ measurableSet_Ioc, hcell j (by omega), smul_eq_mul]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_range_sub, ht0 0 rfl, ht1 (m + 1) rfl]; ring
    rw [h6] at h5
    have h7 : ∫ s, (s - φ s) ∂ℓ₀.KV + ∫ s, (s - φP s) ∂ℓ₀.KP ≤ (1 - u) / (m + 1) := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) k)
    rw [← mul_div_assoc] at h8
    linarith
  refine ⟨ℓ, C, hCcard, fun z hz => ?_, ?_, lotteryAuction_truthful ha0 ha1.le hkn.le ℓ, fun F hF => ?_,
    fun ε ψV ψP mV mP hV hP h1 h2 F hF => ?_⟩
  · rcases Finset.mem_insert.1 hz with h | h
    · rw [h]; exact hτ
    · obtain ⟨j, -, e⟩ := Finset.mem_image.1 h
      rw [← e]; exact ht j
  · unfold Lottery.coinLaw
    rw [ae_add_measure_iff]
    exact ⟨(ae_map_iff (by fun_prop) C.measurableSet).2 hCV, (ae_map_iff (by fun_prop) C.measurableSet).2 hCP⟩
  · rw [loss_lottery ha0 ha1.le hkn.le ℓ lam hF, EReal.coe_le_coe_iff]; exact hbound F hF
  · haveI := hF.prob
    rw [loss_lottery ha0 ha1.le hkn.le _ lam hF, EReal.coe_le_coe_iff]
    have := lotLoss_round_eps (lam := lam) ℓ mV mP hV hP hk hkn ha0 (hCV.mono fun s hs => h1 s hs)
      (hCP.mono fun s hs => h2 s hs) F
    linarith [hbound F hF]

/-- **A finite lottery (from an earlier version of the paper).** For every `m≥1` some lottery with at most `m+1` choices of
(format, threshold) has worst loss at most `V+k(1-u)/m`. Each choice is truthful, and rounding every
price down by at most `ε`, while respecting the floor, adds at most `kε`. -/
theorem finite_lottery (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (ℓ : Lottery a 1) (C : Finset (Bool × ℝ)), C.card ≤ m + 1 ∧ (∀ z ∈ C, z.2 ∈ Set.Icc (uOpt n k lam a) 1) ∧
      (∀ᵐ z ∂ℓ.coinLaw, z ∈ C) ∧ (lotteryAuction ha0 ha1.le hkn.le ℓ : CoinMechanism n k a 1).ExPostTruthful ∧
      (∀ F ∈ Laws a 1, loss lam (lotteryAuction ha0 ha1.le hkn.le ℓ).toMechanism F ≤
        ((Vopt n k lam a + k * (1 - uOpt n k lam a) / m : ℝ) : EReal)) ∧
      ∀ (ε : ℝ) (φV φP : ℝ → ℝ) (mV : Measurable φV) (mP : Measurable φP)
        (hV : ∀ s ∈ Set.Icc a 1, φV s ∈ Set.Icc a 1) (hP : ∀ s ∈ Set.Icc a 1, φP s ∈ Set.Icc a 1),
        (∀ s, (false, s) ∈ C → φV s ≤ s ∧ s - φV s ≤ ε) → (∀ s, (true, s) ∈ C → φP s ≤ s ∧ s - φP s ≤ ε) →
        ∀ F ∈ Laws a 1, loss lam (lotteryAuction ha0 ha1.le hkn.le (ℓ.round φV φP mV mP hV hP)).toMechanism F ≤
          ((Vopt n k lam a + k * (1 - uOpt n k lam a) / m + k * ε : ℝ) : EReal) := by
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have := finite_lottery_succ (n := n) (k := k) (lam := lam) hk hkn hlam ha0 ha1 m
  push_cast
  exact this

end RMUA
