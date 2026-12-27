import RobustMultiUnitAuctions.Theorem6
import RobustMultiUnitAuctions.Proposition6
import RobustMultiUnitAuctions.FullSupply2
import RobustMultiUnitAuctions.FiniteLottery

/-!
# Claims made in prose

* reserves outside `[a,b]` never help, and the two formats coincide at the floor (Section 2);
* the averages (B-3) and the constant revenue of posted prices (Section 4.1);
* departures from standard allocations at every optimum (Section 4.4);
* the finite lottery of prices when `k=n` (from an earlier version of the paper);
* Table 2.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b s lam : ℝ}

/-! ### Reserves -/

/-- At the floor all bids are high and the two formats coincide. -/
theorem pool_floor_iff {v : Fin n → ℝ} (hv : v ∈ box n a b) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    poolWins k a π v i ↔ vickWins k a π v i :=
  ⟨fun h => h.resolve_right fun h' => absurd (hv i).1 (not_le.2 h'.1), Or.inl⟩

/-- Revenue of a common reserve `s` (any real number) when each winner pays the larger of the reserve and
the highest losing bid. -/
noncomputable def reserveRev (k : ℕ) (s : ℝ) (v : Fin n → ℝ) : ℝ :=
  ((min (cnt (Set.Ici s) v) k : ℕ) : ℝ) * max s (ordStat v (k + 1))

open Classical in
/-- For `s ∈ [a,b]` this is the revenue of `Vick(s)`. -/
theorem reserveRev_eq (ha : 0 ≤ a) (hs : s ∈ Set.Icc a b) (hkn : k ≤ n) (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ}
    (hv : v ∈ box n a b) : ∑ i, critPay a b (vickWins k s π) v i = reserveRev k s v := by
  have h1 : ∀ i, critPay a b (vickWins k s π) v i =
      if vickWins k s π v i then max s (ordStat v (k + 1)) else 0 := fun i => by
    unfold critPay
    split_ifs with h
    · exact vick_critPrice ha hs hkn π hv h
    · rfl
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold reserveRev
  rw [← ncard_vickWins (k := k) (s := s) π v, Set.ncard_eq_toFinset_card']
  congr 3; ext i; simp

/-- **Reserves may be restricted to `[a,b]`.** A reserve below `a` never earns more than `a`, and a reserve
above `b` never sells. -/
theorem reserve_clamp (hkn : k ≤ n) {v : Fin n → ℝ} (hv : v ∈ box n a b) :
    (s ≤ a → reserveRev k s v ≤ reserveRev k a v) ∧ (b < s → reserveRev k s v = 0) := by
  have hall : ∀ s ≤ a, cnt (Set.Ici s) v = n := fun s hs => by
    unfold cnt
    exact (congrArg Finset.card (Finset.filter_true_of_mem fun i _ => hs.trans (hv i).1)).trans (by simp)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold reserveRev
    rw [hall s h, hall a le_rfl]
    exact mul_le_mul_of_nonneg_left (max_le_max_right _ h) (Nat.cast_nonneg _)
  · unfold reserveRev
    have : cnt (Set.Ici s) v = 0 := by
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ hi => absurd ((show s ≤ v i from hi).trans (hv i).2) (not_le.2 h)
    rw [this]; simp

/-! ### Averages and posted prices -/

/-- **Equation (B-3).** Both functions average `1/h(Q)`, where `Q` has density `-D'`. -/
theorem averages_eq (hk : 1 ≤ k) (hkn : k < n) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HV n k q = (∫ z in q..1, 1 / h n k z * dD n k z) / ∫ z in q..1, dD n k z ∧
    HP n k q = (∫ z in q..1, (1 - z) / h n k z * dD n k z) / ∫ z in q..1, (1 - z) * dD n k z := by
  have key : ∀ z ∈ Set.Ioo q 1, 1 / h n k z * dD n k z = D n k z / z := fun z hz => by
    have hz0 := h0.trans hz.1
    have hh := h_pos (n := n) hk hkn hz0 hz.2
    have := dD_eq (n := n) hk hkn hz0 hz.2
    rw [this]; field_simp
  have hae : ∀ {f g : ℝ → ℝ}, (∀ z ∈ Set.Ioo q 1, f z = g z) → ∫ z in q..1, f z = ∫ z in q..1, g z := fun {f g} hfg => by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by simp [ae_iff]
    filter_upwards [hne] with t ht ht'
    rw [Set.uIoc_of_le h1.le] at ht'
    exact hfg t ⟨ht'.1, lt_of_le_of_ne ht'.2 ht⟩
  constructor
  · rw [integral_dD hk hkn, hae key]; rfl
  · rw [integral_one_sub_dD hk]
    unfold HP
    rw [I_sub_L h0]
    congr 1
    refine (hae fun z hz => ?_).symm
    rw [← key z hz]; ring

/-- Against the worst law of the middle regime every posted price in `[a,1]` earns `a` from one buyer. -/
theorem posted_price (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (h1 : aLow n k lam < a) (h2 : a < aHigh n k lam)
    {t : ℝ} (ht : t ∈ Set.Icc a 1) : t * wtail (Fstar n k lam a) t = a := by
  obtain ⟨e1, e2, e3⟩ := table_mid h1 h2
  have ha0 : 0 < a := (aLow_spec hk hkn hlam).1.1.trans h1
  have ha1 : a < 1 := h2.trans (aHigh_spec hk hkn hlam).1.2
  have hu : erU (xOpt n k lam a) (cOpt n k lam a) = a := by rw [e1, e3]; unfold erU; ring
  unfold Fstar
  rw [wtail_erLaw (by rw [e1]; exact ha0) (by rw [e1]; exact ha1.le) (by rw [e3]; exact one_pos) (by rw [hu]; exact ht)]
  unfold qs; rw [e1, e3]
  have : t ≠ 0 := (ha0.trans_le ht.1).ne'
  simp only [sub_zero, one_mul]; field_simp

/-! ### Departures from standard allocations -/

/-- **Every optimum departs from standard allocations with positive probability under `F*`** when `a>a̲`:
with positive probability some buyer whose bid is strictly below `v^{(k)}` has a positive chance of service. -/
theorem departure (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr : aLow n k lam < a) {M : Mechanism n k a 1} (hM : IsOptimal lam univ M) :
    0 < iid n (Fstar n k lam a) {v | ∃ i, v i < ordStat v k ∧ 0 < M.x v i} := by
  classical
  have H := thrHyp_opt (a := a) hk hkn hlam ha1
  have hud : erU (xOpt n k lam a) (cOpt n k lam a) = a := by
    rw [erU_table hk hkn hlam]
    rcases lt_or_ge a (aHigh n k lam) with h | h
    · exact (table_mid hr h).2.1
    · exact (table_high hk hkn hlam h).2.1
  set x := xOpt n k lam a
  set c := cOpt n k lam a
  have hF : IsLaw a 1 (Fstar n k lam a) := isLaw_erLaw H.hx H.hx1.le H.hc H.ha
  set F := Fstar n k lam a
  haveI := hF.prob
  have hsl := slacks (n := n) (k := k) hk hkn hlam ha1
  have hΘ : 0 < Theta n k lam x := lt_of_le_of_ne hsl.1 fun h => absurd (hsl.2.2.1.1 h.symm) (not_le.2 hr)
  have hXd : M.service F a = Theta n k lam x := (theorem2 hk hkn hlam ha0 ha1 hM).2.2.2.1
  by_contra hcon
  have hnull : iid n F {v | ∃ i, v i < ordStat v k ∧ 0 < M.x v i} = 0 := by simpa using hcon
  have hae : ∀ᵐ v ∂(iid n F), ∀ i, v i < ordStat v k → M.x v i ≤ 0 := by
    have : ∀ᵐ v ∂(iid n F), ¬ ∃ i, v i < ordStat v k ∧ 0 < M.x v i := by rw [ae_iff]; simpa using hnull
    filter_upwards [this] with v hv i hi
    by_contra h; exact hv ⟨i, hi, not_le.1 h⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- the service bound just above the floor
  have hbd : ∀ t ∈ Set.Ioo a 1, Theta n k lam x ≤ D n k (qs x c t) := by
    intro t ht
    have h1 : ∀ i : Fin n, ∀ᵐ s ∂F, ∀ᵐ v ∂(iid n F), Function.update v i s i < ordStat (Function.update v i s) k →
        M.x (Function.update v i s) i ≤ 0 := fun i =>
      Measure.ae_ae_of_ae_prod ((measurePreserving_update F i).quasiMeasurePreserving.ae
        (hae.mono fun v hv => hv i))
    have h2 : ∀ᵐ s ∂F, s ∈ Set.Icc a 1 ∧ ∀ i : Fin n, ∀ᵐ v ∂(iid n F),
        Function.update v i s i < ordStat (Function.update v i s) k → M.x (Function.update v i s) i ≤ 0 :=
      hF.ae_mem.and (ae_all_iff.2 h1)
    have hqt : wtail F t = qs x c t := wtail_erLaw H.hx H.hx1.le H.hc (by rw [hud]; exact ⟨ht.1.le, ht.2.le⟩)
    have hqlt : qs x c t < 1 := by
      have := qs_strictAntiOn (x := x) (c := c) H.hx H.hc (show erU x c ∈ Set.Ici (erU x c) from Set.mem_Ici.2 le_rfl)
        (show t ∈ Set.Ici (erU x c) by rw [hud]; exact ht.1.le) (by rw [hud]; exact ht.1)
      rwa [qs_u H.hx H.hc] at this
    -- some value below `t` is typical
    obtain ⟨s, ⟨hs, hs'⟩, hst⟩ : ∃ s, (s ∈ Set.Icc a 1 ∧ ∀ i : Fin n, ∀ᵐ v ∂(iid n F),
        Function.update v i s i < ordStat (Function.update v i s) k → M.x (Function.update v i s) i ≤ 0) ∧ s < t := by
      by_contra hno
      push Not at hno
      have h3 : ∀ᵐ s ∂F, s ∈ Set.Ici t := h2.mono fun s hs => hno s hs
      have h4 : wtail F t = 1 := by
        unfold wtail; rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Ici).1 h3]; simp
      rw [hqt] at h4; exact hqlt.ne h4
    have h5 : M.service F s ≤ D n k (qs x c t) := by
      unfold Mechanism.service
      rw [div_le_iff₀ hn0]
      calc ∑ i, ∫ v, M.xi v i s ∂(iid n F) ≤ ∑ _i : Fin n, D n k (qs x c t) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h6 : ∫ v, (if cntOn (Finset.univ.erase i) (Set.Ici t) v < k then (1 : ℝ) else 0) ∂(iid n F) =
                D n k (qs x c t) := by
              rw [integral_cntOn F (Finset.univ.erase i) measurableSet_Ici (fun j => if j < k then (1 : ℝ) else 0),
                Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              unfold D; rw [← hqt]; rfl
            rw [← h6]
            refine integral_mono_ae (M.integrable_xi_left hF i hs) ?_ ?_
            · refine Integrable.of_bound (C := 1) (Measurable.ite (measurable_cntOn _ measurableSet_Ici measurableSet_Iio)
                measurable_const measurable_const).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
              split_ifs <;> simp
            filter_upwards [hs' i, hF.ae_box (n := n)] with v hv hvb
            split_ifs with h7
            · exact M.x_le_one _ (box_update hvb i hs) i
            · refine hv ?_
              rw [Function.update_self]
              refine hst.trans_le ((le_ordStat_iff _ hk hkn.le t).2 ?_)
              refine (not_lt.1 h7).trans ?_
              unfold cntOn cnt
              refine Finset.card_le_card fun j hj => ?_
              rw [Finset.mem_filter] at hj ⊢
              refine ⟨Finset.mem_univ j, ?_⟩
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj.1)]; exact hj.2
        _ = D n k (qs x c t) * n := by simp [mul_comm]
    rw [← hXd]
    exact (M.service_mono hF ⟨le_rfl, ha1.le⟩ hs hs.1).trans h5
  -- let `t ↓ a`
  have hq : Tendsto (fun t => D n k (qs x c t)) (𝓝[>] a) (𝓝 0) := by
    have h1 : ContinuousAt (qs x c) a := by
      exact (hasDerivAt_qs (x := x) (c := c) (t := a) H.hx H.hc hud.le).continuousAt
    have h2 : D n k (qs x c a) = 0 := by rw [← hud, qs_u H.hx H.hc, D_one hkn]
    have h3 : ContinuousAt (fun t => D n k (qs x c t)) a := (continuous_D (n := n) (k := k)).continuousAt.comp h1
    have h4 : Tendsto (fun t => D n k (qs x c t)) (𝓝 a) (𝓝 (D n k (qs x c a))) := h3
    rw [h2] at h4; exact h4.mono_left nhdsWithin_le_nhds
  have hle : Theta n k lam x ≤ 0 := by
    refine ge_of_tendsto hq ?_
    filter_upwards [Ioo_mem_nhdsGT ha1] with t ht using hbd t ht
  linarith

/-! ### Full supply: regret `n/e` and the finite price lottery -/

/-- At `a=0`, `λ=1`, `k=n` the total regret is `n/e`. -/
theorem full_supply_e (n : ℕ) : Vfull n 1 0 = n / Real.exp 1 := by
  unfold Vfull xFull
  rw [max_eq_right (Real.exp_pos _).le, Real.log_exp]
  norm_num
  rw [Real.exp_neg]; ring

/-- Lowering the common price from `s` to `s'` loses at most `n(s-s')`. -/
theorem price_lower (hn : 1 ≤ n) (F : Measure ℝ) [IsProbabilityMeasure F] {s s' : ℝ} (h0 : 0 ≤ s') (h : s' ≤ s) :
    RV n n 1 F s ≤ RV n n 1 F s' + n * (s - s') := by
  rw [RV_full hn, RV_full hn]
  have h1 := wtail_mem F s
  have h2 : wtail F s ≤ wtail F s' := wtail_antitone F h
  have h3 : s * wtail F s ≤ s' * wtail F s' + (s - s') := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h0, mul_le_of_le_one_right (sub_nonneg.2 h) h1.2]
  have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- **A finite price lottery (from an earlier version of the paper).** With `k=n`, some lottery over at most `m` prices has worst loss at most
`V+n(1-x)/m`. -/
theorem finite_price_lottery (hn : 1 ≤ n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (ℓ : Lottery a 1) (C : Finset ℝ), ℓ.KP = 0 ∧ C.card ≤ m ∧ (∀ s ∈ C, s ∈ Set.Icc (xFull lam a) 1) ∧
      (∀ᵐ s ∂ℓ.KV, s ∈ C) ∧ (lotteryAuction ha0 ha1.le (le_refl n) ℓ : CoinMechanism n n a 1).ExPostTruthful ∧
      ∀ F ∈ Laws a 1, loss lam (lotteryAuction ha0 ha1.le (le_refl n) ℓ).toMechanism F ≤
        ((Vfull n lam a + n * (1 - xFull lam a) / m : ℝ) : EReal) := by
  obtain ⟨hx, hx1, hdx, hK⟩ := xFull_mem (a := a) hlam ha1
  obtain ⟨-, -, hup, -⟩ := full_supply (n := n) hn hlam ha0 ha1
  set x := xFull lam a with hxdef
  set ℓ₀ := priceLottery (a := a) hx hx1 hlam hK hdx
  obtain ⟨hc0, hc1⟩ := priceLottery_cdf (a := a) hx hx1 hlam hK hdx
  haveI hP : IsProbabilityMeasure ℓ₀.KV := reserve_prob ℓ₀ rfl
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set t : ℕ → ℝ := fun j => max x (Real.exp ((min (j : ℝ) m / m - 1) / lam))
  have ht : ∀ j, t j ∈ Set.Icc x 1 := fun j => by
    refine ⟨le_max_left _ _, max_le hx1.le ?_⟩
    rw [Real.exp_le_one_iff]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hlam.le
    rw [sub_nonpos, div_le_one hm0]; exact min_le_right _ _
  have htmono : Monotone t := fun i j hij => by
    refine max_le_max_left _ (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right ?_ hm0.le) _) hlam.le
    exact min_le_min_right _ (by exact_mod_cast hij)
  have ht0 : t 0 = x := by
    refine max_eq_left (le_trans (le_of_eq ?_) (le_max_right a _))
    have : min ((0 : ℕ) : ℝ) m = 0 := by rw [Nat.cast_zero]; exact min_eq_left hm0.le
    rw [this]; congr 1; ring
  have htm : t m = 1 := by
    simp only [t]; rw [min_self, div_self hm0.ne', sub_self, zero_div, Real.exp_zero]; exact max_eq_right hx1.le
  have hcdft : ∀ j, ℓ₀.cdf (t j) = max (1 + lam * Real.log x) (min (j : ℝ) m / m) := fun j => by
    rw [hc1 _ (ht j)]
    simp only [t]
    rcases le_total x (Real.exp ((min (j : ℝ) m / m - 1) / lam)) with h | h
    · rw [max_eq_right h, Real.log_exp]
      have h2 : Real.log x ≤ (min (j : ℝ) m / m - 1) / lam := (Real.log_le_iff_le_exp hx).2 h
      rw [le_div_iff₀ hlam] at h2
      rw [max_eq_right (by linarith)]; field_simp; ring
    · rw [max_eq_left h]
      have h2 : (min (j : ℝ) m / m - 1) / lam ≤ Real.log x := (Real.le_log_iff_exp_le hx).2 h
      rw [div_le_iff₀ hlam] at h2
      rw [max_eq_left (by linarith)]
  set φ := gridDown t x (m - 1)
  have hφm : Measurable φ := (gridDown_mono (fun j => (ht j).1) (m - 1)).measurable
  have hφval : ∀ s, ∃ j < m, φ s = t j ∧ (t j < s ∨ t j = x) := fun s => by
    obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (m - 1 + 1)) ⟨0, by simp⟩
      fun j => if t j < s then t j else x
    rw [Finset.mem_range] at hj
    have e' : φ s = if t j < s then t j else x := e
    split_ifs at e' with h
    · exact ⟨j, by omega, e', Or.inl h⟩
    · exact ⟨0, by omega, by rw [e', ht0], Or.inr ht0⟩
  have hφIcc : ∀ s, φ s ∈ Set.Icc x 1 := fun s => by obtain ⟨j, -, e, -⟩ := hφval s; rw [e]; exact ht j
  have hφle : ∀ s, x ≤ s → φ s ≤ s := fun s hs => by
    obtain ⟨j, -, e, h⟩ := hφval s
    rw [e]; rcases h with h | h
    · exact h.le
    · rw [h]; exact hs
  have hφge : ∀ s, ∀ j < m, t j < s → t j ≤ φ s := fun s j hj h => by
    have := Finset.le_sup' (fun j => if t j < s then t j else x) (Finset.mem_range.2 (by omega : j < m - 1 + 1))
    simp only [if_pos h] at this; exact this
  have dd : ∀ y ∈ Set.Icc x 1, y ∈ Set.Icc a 1 := fun y hy => ⟨hdx.trans hy.1, hy.2⟩
  set ℓ := ℓ₀.round φ φ hφm hφm (fun s _ => dd _ (hφIcc s)) (fun s _ => dd _ (hφIcc s))
  have hKP : ℓ.KP = 0 := by change (0 : Measure ℝ).map φ = 0; simp
  have hae : ∀ᵐ s ∂ℓ₀.KV, s ∈ Set.Icc x 1 := by
    have h1 := priceLaw_supp (a := x) hx hx1 hlam hK le_rfl
    exact ae_iff.2 h1
  refine ⟨ℓ, (Finset.range m).image t, hKP, Finset.card_image_le.trans (by simp), fun s hs => ?_, ?_,
    lotteryAuction_truthful ha0 ha1.le le_rfl ℓ, fun F hF => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs; exact ht j
  · change ∀ᵐ s ∂(ℓ₀.KV.map φ), _
    refine (ae_map_iff hφm.aemeasurable (((Finset.range m).image t).measurableSet)).2 (Eventually.of_forall fun s => ?_)
    obtain ⟨j, hj, e, -⟩ := hφval s
    exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, e.symm⟩
  haveI := hF.prob
  rw [loss_lottery ha0 ha1.le le_rfl ℓ lam hF, EReal.coe_le_coe_iff]
  have h0 := hup F hF
  rw [loss_lottery ha0 ha1.le le_rfl _ lam hF, EReal.coe_le_coe_iff] at h0
  have g1 : Integrable (fun s => s - φ s) ℓ₀.KV := integrable_gap ℓ₀.suppV hφm fun s _ => dd _ (hφIcc s)
  have hRVm : Measurable fun s => RV n n 1 F s := by
    simp_rw [RV_full hn]; exact (measurable_id.mul (measurable_wtail F)).const_mul _
  have iR : ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ᵐ s ∂ℓ₀.KV, ψ s ∈ Set.Icc x 1) → Integrable (fun s => RV n n 1 F (ψ s)) ℓ₀.KV :=
    fun ψ hψ hψ2 => Integrable.of_bound (C := n) (hRVm.comp hψ).aestronglyMeasurable (hψ2.mono fun s hs => by
      have h2 := wtail_mem F (ψ s)
      have h3 : 0 ≤ ψ s * wtail F (ψ s) := mul_nonneg (hx.le.trans hs.1) h2.1
      have h4 : ψ s * wtail F (ψ s) ≤ 1 := mul_le_one₀ hs.2 h2.1 h2.2
      rw [RV_full hn, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) h3)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg n) h4)
  have h1 : ∫ s, RV n n 1 F s ∂ℓ₀.KV ≤ ∫ s, (RV n n 1 F (φ s) + n * (s - φ s)) ∂ℓ₀.KV := by
    refine integral_mono_ae (iR id measurable_id hae) ((iR φ hφm (Eventually.of_forall hφIcc)).add (g1.const_mul _)) ?_
    filter_upwards [hae] with s hs
    exact price_lower hn F (hx.le.trans (hφIcc s).1) (hφle s hs.1)
  rw [integral_add (iR φ hφm (Eventually.of_forall hφIcc)) (g1.const_mul _), integral_const_mul] at h1
  have h2 : ∫ s, RV n n 1 F s ∂ℓ.KV = ∫ s, RV n n 1 F (φ s) ∂ℓ₀.KV :=
    integral_map hφm.aemeasurable hRVm.aestronglyMeasurable
  have hcell : ∀ j < m, ℓ₀.KV.real (Set.Ioc (t j) (t (j + 1))) ≤ 1 / m := fun j hj => by
    have e1 : Set.Ioc (t j) (t (j + 1)) = Set.Iic (t (j + 1)) \ Set.Iic (t j) := by
      ext z; simp only [Set.mem_Ioc, Set.mem_diff, Set.mem_Iic, not_le]; tauto
    have hcdfV : ∀ z, ℓ₀.KV.real (Set.Iic z) = ℓ₀.cdf z := fun z => by
      unfold Lottery.cdf; change _ = (ℓ₀.KV + 0).real _; rw [add_zero]
    rw [e1, measureReal_diff (Set.Iic_subset_Iic.2 (htmono (Nat.le_succ j))) measurableSet_Iic, hcdfV, hcdfV,
      hcdft, hcdft, min_eq_left (by exact_mod_cast hj : ((j + 1 : ℕ) : ℝ) ≤ m),
      min_eq_left (by exact_mod_cast hj.le : (j : ℝ) ≤ m)]
    have h3 : ((j + 1 : ℕ) : ℝ) / m = j / m + 1 / m := by push_cast; ring
    have h4 : (0 : ℝ) < 1 / m := by positivity
    rw [h3, sub_le_iff_le_add]
    refine max_le ?_ ?_
    · linarith [le_max_left (1 + lam * Real.log x) ((j : ℝ) / m)]
    · linarith [le_max_right (1 + lam * Real.log x) ((j : ℝ) / m)]
  have h5 : ∫ s, (s - φ s) ∂ℓ₀.KV ≤ ∫ s, ∑ j ∈ Finset.range m,
      (Set.Ioc (t j) (t (j + 1))).indicator (fun _ => t (j + 1) - t j) s ∂ℓ₀.KV := by
    refine integral_mono_ae g1 (integrable_finset_sum _ fun j _ =>
      (integrable_const _).indicator measurableSet_Ioc) ?_
    filter_upwards [hae] with s hs
    have hnn : ∀ i ∈ Finset.range m, 0 ≤ (Set.Ioc (t i) (t (i + 1))).indicator (fun _ => t (i + 1) - t i) s :=
      fun i _ => Set.indicator_nonneg (fun _ _ => sub_nonneg.2 (htmono (Nat.le_succ i))) s
    rcases hs.1.eq_or_lt with h | h
    · refine le_trans ?_ (Finset.sum_nonneg hnn)
      linarith [(hφIcc s).1]
    have hex : ∃ j, s ≤ t (j + 1) := ⟨m - 1, by rw [Nat.sub_add_cancel hm, htm]; exact hs.2⟩
    set j := Nat.find hex
    have hj1 : s ≤ t (j + 1) := Nat.find_spec hex
    have hjm : j < m := by
      have : j ≤ m - 1 := Nat.find_min' hex (by rw [Nat.sub_add_cancel hm, htm]; exact hs.2)
      omega
    have hj2 : t j < s := by
      rcases Nat.eq_zero_or_pos j with h' | h'
      · rw [h', ht0]; exact h
      · have := Nat.find_min hex (m := j - 1) (by omega)
        rwa [not_le, Nat.sub_add_cancel h'] at this
    have h6 : s - φ s ≤ t (j + 1) - t j := by linarith [hφge s j hjm hj2]
    refine h6.trans ?_
    have h7 := Finset.single_le_sum (f := fun j => (Set.Ioc (t j) (t (j + 1))).indicator (fun _ => t (j + 1) - t j) s)
      hnn (Finset.mem_range.2 hjm)
    beta_reduce at h7
    rwa [Set.indicator_of_mem (show s ∈ Set.Ioc (t j) (t (j + 1)) from ⟨hj2, hj1⟩)] at h7
  rw [integral_finset_sum _ fun j _ => (integrable_const _).indicator measurableSet_Ioc] at h5
  have h6 : ∑ j ∈ Finset.range m, ∫ s, (Set.Ioc (t j) (t (j + 1))).indicator (fun _ => t (j + 1) - t j) s ∂ℓ₀.KV ≤
      (1 - x) / m := by
    calc _ ≤ ∑ j ∈ Finset.range m, 1 / m * (t (j + 1) - t j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hcell j hj) (sub_nonneg.2 (htmono (Nat.le_succ j)))
      _ = (1 - x) / m := by rw [← Finset.mul_sum, Finset.sum_range_sub, ht0, htm]; ring
  have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) (Nat.cast_nonneg (α := ℝ) n)
  rw [← mul_div_assoc] at h7
  unfold lotLoss at h0 ⊢
  rw [hKP, integral_zero_measure, h2]
  have e0 : ℓ₀.KP = 0 := rfl
  rw [e0, integral_zero_measure] at h0
  linarith

end RMUA
