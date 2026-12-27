import RobustMultiUnitAuctions.JointLaw

/-!
# The loss of a lottery under a joint law (Appendix A.3)

`lossJ_lottery` writes the loss of a lottery with densities as a constant plus an integral over
price levels of `E_H[φ_t(N_t)]`, for every joint law `H`. `lossJ_le_of_levels` combines it with
(A-10).
-/

namespace RMUA
open Finset MeasureTheory Set Filter

variable {n k : ℕ} {a b lam : ℝ}

theorem IsJointLaw.ae_box {H : Measure (Fin n → ℝ)} (hH : IsJointLaw n a b H) :
    ∀ᵐ v ∂H, v ∈ box n a b := by rw [ae_iff]; exact hH.supp

/-- Weak and strict counts differ at finitely many price levels. -/
theorem cnt_Ici_ae_eq (v : Fin n → ℝ) (ν : Measure ℝ) [NoAtoms ν] :
    ∀ᵐ t ∂ν, cnt (Ici t) v = cnt (Ioi t) v := by
  have h : ∀ᵐ t ∂ν, ∀ i, t ≠ v i := ae_all_iff.2 fun i => Measure.ae_ne ν (v i)
  filter_upwards [h] with t ht
  unfold cnt
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ici, Set.mem_Ioi]
  exact ⟨fun h => lt_of_le_of_ne h (ht i), le_of_lt⟩

theorem measurable_cnt_level (v : Fin n → ℝ) (g : ℕ → ℝ) : Measurable fun t => g (cnt (Ioi t) v) :=
  (measurable_from_nat (f := g)).comp (measurable_cnt_Ioi.comp (measurable_id.prodMk measurable_const))

theorem measurable_cnt_Ici_level (v : Fin n → ℝ) (g : ℕ → ℝ) :
    Measurable fun t => g (cnt (Ici t) v) := by
  classical
  refine (measurable_from_nat (f := g)).comp ?_
  exact measurable_card_filter (P := fun i (t : ℝ) => v i ∈ Ici t) fun i =>
    measurableSet_le measurable_id measurable_const

theorem abs_comp_cnt_le (g : ℕ → ℝ) (S : Set ℝ) (v : Fin n → ℝ) :
    |g (cnt S v)| ≤ ∑ j ∈ range (n + 1), |g j| :=
  single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _) (by simp [cnt_le])

/-- Expected payments of a lottery at a given profile. -/
theorem sum_p_lottery (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b) {v : Fin n → ℝ}
    (hv : v ∈ box n a b) :
    ∑ i, (lotteryAuction ha hab hkn ℓ).toMechanism.p v i =
      ∫ s, (s * ((min (cnt (Ici s) v) k : ℕ) : ℝ) + k * max (ordStat v (k + 1) - s) 0) ∂ℓ.KV +
      ∫ s, (k * a + (s - a) * bfun n k (cnt (Ici s) v) + k * max (ordStat v (k + 1) - s) 0)
        ∂ℓ.KP := by
  rw [sum_p_lotteryAuction ha hab hkn ℓ]
  have hint : Integrable (fun ω => lotPay k a b ω v) (ℓ.coinLaw.prod (permLaw n)) := by
    refine Integrable.of_bound (C := n * b) (((measurable_lotPay hab).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    have := lotPay_mem (k := k) ha hab ω v
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  rw [integral_prod _ hint, ℓ.integral_coinLaw hint.integral_prod_left]
  congr 1
  · refine integral_congr_ae (ℓ.suppV.mono fun s hs => ?_)
    have : ∀ π : Equiv.Perm (Fin n), lotPay k a b ((false, s), π) v =
        s * ((min (cnt (Ici s) v) k : ℕ) : ℝ) + k * max (ordStat v (k + 1) - s) 0 := fun π => by
      rw [← vick_revenue ha hs hkn π hv]; simp [lotPay, lotteryWins_false]
    simp [this]
  · refine integral_congr_ae (ℓ.suppP.mono fun s hs => ?_)
    beta_reduce
    rw [integral_permLaw, ← pool_revenue ha hs hkn hv]
    simp [lotPay, lotteryWins_true]

namespace Lottery.HasDensities
variable {ℓ : Lottery a b} {β : ℝ} {gV gP : ℝ → ℝ} (H : ℓ.HasDensities β gV gP)
include H

theorem integral_KV {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f ℓ.KV) :
    ∫ s, f s ∂ℓ.KV = β * f a + ∫ s in Set.Ioo a b, gV s * f s := by
  rw [H.eqV] at hi ⊢
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure, integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable, integral_dens_part H.mV H.nnV,
    ENNReal.toReal_ofReal H.β_nonneg, smul_eq_mul]

theorem integral_KP (f : ℝ → ℝ) : ∫ s, f s ∂ℓ.KP = ∫ s in Set.Ioo a b, gP s * f s := by
  rw [H.eqP, integral_dens_part H.mP H.nnP]

omit H in
theorem cdf_mono : Monotone ℓ.cdf := fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)

omit H in
theorem cdf_mem (t : ℝ) : ℓ.cdf t ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The loss of the lottery at one profile. -/
theorem profile_layers (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) {v : Fin n → ℝ}
    (hv : v ∈ box n a b) :
    lam * topSum k v - ∑ i, (lotteryAuction ha hab hkn ℓ).toMechanism.p v i =
      k * a * (lam - β - ∫ t in a..b, gP t) +
      ∫ t in a..b, levelφ n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (cnt (Ioi t) v) := by
  set Q : ℕ → ℝ := fun j => ((min j k : ℕ) : ℝ) with hQ
  set c : ℕ → ℝ := fun j => k * if k < j then 1 else 0 with hc
  have hQk : ∀ j, |Q j| ≤ k := fun j => by
    simp only [hQ]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast min_le_right _ _
  have hck : ∀ j, |c j| ≤ k := fun j => by
    simp only [hc]; split_ifs <;> simp
  set BB := ∑ j ∈ range (n + 1), |bfun n k j|
  have hB : ∀ s, |bfun n k (cnt (Ici s) v)| ≤ BB := fun s => abs_comp_cnt_le _ _ _
  have hB' : ∀ s, |bfun n k (cnt (Ioi s) v)| ≤ BB := fun s => abs_comp_cnt_le _ _ _
  -- the excess term
  have hexc : ∀ s ∈ Set.Icc a b, (k : ℝ) * max (ordStat v (k + 1) - s) 0 =
      ∫ t in s..b, c (cnt (Ioi t) v) := fun s hs => excess_eq ha hs hkn hv
  have hmexc : Continuous fun s : ℝ => (k : ℝ) * max (ordStat v (k + 1) - s) 0 := by fun_prop
  have iexc : ∀ K : Measure ℝ, IsFiniteMeasure K → (∀ᵐ s ∂K, s ∈ Set.Icc a b) →
      Integrable (fun s => (k : ℝ) * max (ordStat v (k + 1) - s) 0) K := by
    intro K _ hK
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b)
      hmexc.continuousOn
    exact Integrable.of_bound hmexc.aestronglyMeasurable M (hK.mono fun s hs => hM s hs)
  have eexc : ∀ K : Measure ℝ, IsFiniteMeasure K → (∀ᵐ s ∂K, s ∈ Set.Icc a b) →
      ∫ s, (k : ℝ) * max (ordStat v (k + 1) - s) 0 ∂K =
        ∫ t in a..b, K.real (Iic t) * c (cnt (Ioi t) v) := by
    intro K _ hK
    rw [integral_congr_ae (hK.mono fun s hs => hexc s hs)]
    exact integral_tail_integral hK (measurable_cnt_level v c) (fun t => hck _) hab
  have mQ : Measurable fun s => s * Q (cnt (Ici s) v) :=
    measurable_id.mul (measurable_cnt_Ici_level v Q)
  have mP : Measurable fun s => (s - a) * bfun n k (cnt (Ici s) v) :=
    (measurable_id.sub_const a).mul (measurable_cnt_Ici_level v _)
  have iQ : Integrable (fun s => s * Q (cnt (Ici s) v)) ℓ.KV := by
    refine Integrable.of_bound (C := max |a| |b| * k) mQ.aestronglyMeasurable
      (ℓ.suppV.mono fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_le_max_abs_abs hs.1 hs.2) (hQk _) (abs_nonneg _) (by positivity)
  have iP : Integrable (fun s => (s - a) * bfun n k (cnt (Ici s) v)) ℓ.KP := by
    refine Integrable.of_bound (C := (b - a) * BB) mP.aestronglyMeasurable
      (ℓ.suppP.mono fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]) (hB _)
      (abs_nonneg _) (by linarith)
  have hQa : Q (cnt (Ici a) v) = k := by
    have : cnt (Ici a) v = n := by
      have h1 : ∀ i, a ≤ v i := fun i => (hv i).1
      simp [cnt, h1]
    simp only [hQ]; rw [this, min_eq_right hkn]
  have hIoo : ∀ f : ℝ → ℝ, ∫ t in Set.Ioo a b, f t = ∫ t in a..b, f t := fun f => by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have eV : ∫ s, s * Q (cnt (Ici s) v) ∂ℓ.KV = β * (a * k) +
      ∫ t in a..b, t * gV t * Q (cnt (Ioi t) v) := by
    rw [H.integral_KV mQ iQ, hQa, ← hIoo]
    congr 1
    refine integral_congr_ae ((cnt_Ici_ae_eq v _).mono fun t ht => ?_)
    beta_reduce; rw [ht]; ring
  have eP : ∫ s, (s - a) * bfun n k (cnt (Ici s) v) ∂ℓ.KP =
      ∫ t in a..b, (t - a) * gP t * bfun n k (cnt (Ioi t) v) := by
    rw [H.integral_KP, ← hIoo]
    refine integral_congr_ae ((cnt_Ici_ae_eq v _).mono fun t ht => ?_)
    beta_reduce; rw [ht]; ring
  have hcdf : ∀ t, ℓ.cdf t = ℓ.KV.real (Iic t) + ℓ.KP.real (Iic t) := fun t => by
    unfold Lottery.cdf; rw [measureReal_add_apply]
  -- integrability in the price level
  have jbd : ∀ (g : ℕ → ℝ) (m : ℝ → ℝ) (B : ℝ), Measurable m → (∀ t, |m t| ≤ B) →
      IntervalIntegrable (fun t => m t * g (cnt (Ioi t) v)) volume a b := by
    intro g m B hm hmB
    refine (intervalIntegrable_const (c := B * ∑ j ∈ range (n + 1), |g j|)).mono_fun
      (hm.mul (measurable_cnt_level v g)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hmB t) (abs_comp_cnt_le g _ v) (abs_nonneg _)
      ((abs_nonneg _).trans (hmB t))).trans (le_abs_self _)
  have jK : ∀ K : Measure ℝ, IsFiniteMeasure K →
      IntervalIntegrable (fun t => K.real (Iic t) * c (cnt (Ioi t) v)) volume a b := by
    intro K _
    refine jbd c (fun t => K.real (Iic t)) (K.real univ)
      (Monotone.measurable fun s t h => measureReal_mono (Iic_subset_Iic.2 h)) fun t => ?_
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _)
  have jQ : IntervalIntegrable (fun t => lam * Q (cnt (Ioi t) v)) volume a b :=
    jbd Q (fun _ => lam) |lam| measurable_const fun _ => le_rfl
  have jV : IntervalIntegrable (fun t => t * gV t * Q (cnt (Ioi t) v)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine Integrable.mono' (H.iV.mul_const (max |a| |b| * k))
      ((measurable_id.mul H.mV).mul (measurable_cnt_level v Q)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (H.nnV t), mul_comm |t|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_le_max_abs_abs ht.1.le ht.2.le) (hQk _)
      (abs_nonneg _) (by positivity)) (H.nnV t)
  have jP : IntervalIntegrable (fun t => (t - a) * gP t * bfun n k (cnt (Ioi t) v)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine Integrable.mono' (H.iP.mul_const ((b - a) * BB))
      (((measurable_id.sub_const a).mul H.mP).mul (measurable_cnt_level v _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (H.nnP t), mul_comm |t - a|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]) (hB' _)
      (abs_nonneg _) (by linarith)) (H.nnP t)
  have eφ : (∫ t in a..b, levelφ n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (cnt (Ioi t) v)) =
      lam * (∫ t in a..b, Q (cnt (Ioi t) v)) - (∫ t in a..b, t * gV t * Q (cnt (Ioi t) v)) -
        (∫ t in a..b, (t - a) * gP t * bfun n k (cnt (Ioi t) v)) -
        (∫ t in a..b, ℓ.KV.real (Iic t) * c (cnt (Ioi t) v)) -
        ∫ t in a..b, ℓ.KP.real (Iic t) * c (cnt (Ioi t) v) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub jQ jV,
      ← intervalIntegral.integral_sub (jQ.sub jV) jP,
      ← intervalIntegral.integral_sub ((jQ.sub jV).sub jP) (jK _ inferInstance),
      ← intervalIntegral.integral_sub (((jQ.sub jV).sub jP).sub (jK _ inferInstance))
        (jK _ inferInstance)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [levelφ, hQ, hc]; rw [hcdf t]; ring
  have iP' : Integrable (fun s => (k : ℝ) * a + (s - a) * bfun n k (cnt (Ici s) v)) ℓ.KP :=
    (integrable_const _).add iP
  rw [sum_p_lottery ha hab hkn ℓ hv, topSum_eq hab hv hkn,
    integral_add iQ (iexc _ inferInstance ℓ.suppV),
    integral_add iP' (iexc _ inferInstance ℓ.suppP),
    integral_add (integrable_const _) iP, eexc _ inferInstance ℓ.suppV, eexc _ inferInstance ℓ.suppP,
    eV, eP, eφ, ← H.mass_P hab]
  simp only [integral_const, smul_eq_mul]
  ring

/-- The integrand is integrable over profiles and price levels. -/
theorem integrable_levelφ (hab : a ≤ b) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    Integrable (fun z : (Fin n → ℝ) × ℝ =>
      levelφ n k lam (z.2 * gV z.2) ((z.2 - a) * gP z.2) (ℓ.cdf z.2) (cnt (Ioi z.2) z.1))
      (μ.prod (volume.restrict (Set.Ioo a b))) := by
  set M := max |a| |b|
  set BB := ∑ j ∈ range (n + 1), |bfun n k j|
  have hg : ∀ g : ℕ → ℝ, Measurable fun z : (Fin n → ℝ) × ℝ => g (cnt (Ioi z.2) z.1) := fun g =>
    (measurable_from_nat (f := g)).comp (measurable_cnt_Ioi.comp measurable_swap)
  have hmV := H.mV
  have hmP := H.mP
  have hmc : Measurable ℓ.cdf := (cdf_mono (ℓ := ℓ)).measurable
  have hdom : Integrable (fun t => (|lam| * k + k) + gV t * (M * k) + gP t * ((b - a) * BB))
      (volume.restrict (Set.Ioo a b)) :=
    ((integrable_const _).add (H.iV.mul_const _)).add (H.iP.mul_const _)
  refine Integrable.mono' (hdom.comp_snd μ) ?_ ?_
  · unfold levelφ
    have h1 := hg fun j => ((min j k : ℕ) : ℝ)
    have h2 := hg (bfun n k)
    have h3 := hg fun j => (k : ℝ) * if k < j then 1 else 0
    exact ((((measurable_const.sub (measurable_snd.mul (hmV.comp measurable_snd))).mul h1).sub
      (((measurable_snd.sub_const a).mul (hmP.comp measurable_snd)).mul h2)).sub
      ((hmc.comp measurable_snd).mul h3)).aestronglyMeasurable
  · have h0 : ∀ᵐ z ∂(μ.prod (volume.restrict (Set.Ioo a b))), z.2 ∈ Set.Ioo a b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h0] with z ht
    have hgV := H.nnV z.2
    have hgP := H.nnP z.2
    have e1 : |((min (cnt (Ioi z.2) z.1) k : ℕ) : ℝ)| ≤ k := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast min_le_right _ _
    have e2 : |bfun n k (cnt (Ioi z.2) z.1)| ≤ BB := abs_comp_cnt_le _ _ _
    have e3 : |(k : ℝ) * if k < cnt (Ioi z.2) z.1 then 1 else 0| ≤ k := by split_ifs <;> simp
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hM : |z.2| ≤ M := abs_le_max_abs_abs ht.1.le ht.2.le
    have hda : |z.2 - a| ≤ b - a := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have hcd := cdf_mem (ℓ := ℓ) z.2
    have f1 : |(lam - z.2 * gV z.2) * ((min (cnt (Ioi z.2) z.1) k : ℕ) : ℝ)| ≤
        |lam| * k + gV z.2 * (M * k) := by
      rw [abs_mul]
      have : |lam - z.2 * gV z.2| ≤ |lam| + M * gV z.2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hgV]; linarith [mul_le_mul_of_nonneg_right hM hgV]
      calc _ ≤ (|lam| + M * gV z.2) * k := mul_le_mul this e1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have f2 : |(z.2 - a) * gP z.2 * bfun n k (cnt (Ioi z.2) z.1)| ≤ gP z.2 * ((b - a) * BB) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hgP]
      calc _ ≤ (b - a) * gP z.2 * BB := mul_le_mul (mul_le_mul_of_nonneg_right hda hgP) e2
            (abs_nonneg _) (mul_nonneg (by linarith) hgP)
        _ = _ := by ring
    have f3 : |ℓ.cdf z.2 * ((k : ℝ) * if k < cnt (Ioi z.2) z.1 then 1 else 0)| ≤ k := by
      rw [abs_mul, abs_of_nonneg hcd.1]
      calc _ ≤ 1 * (k : ℝ) := mul_le_mul hcd.2 e3 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [Real.norm_eq_abs]
    unfold levelφ
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    linarith

/-- **The loss of a lottery under any joint law**, organized by price level. -/
theorem lossJ_lottery (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) {μ : Measure (Fin n → ℝ)}
    (hμ : IsJointLaw n a b μ) :
    lossJ lam (lotteryAuction ha hab hkn ℓ).toMechanism μ =
      ((k * a * (lam - β - ∫ t in a..b, gP t) + ∫ t in Set.Ioo a b,
        (∫ v, levelφ n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (cnt (Ioi t) v) ∂μ) : ℝ) :
        EReal) := by
  haveI := hμ.prob
  have h1 : Integrable (fun v => ∑ i, (lotteryAuction ha hab hkn ℓ).toMechanism.p v i) μ := by
    simp_rw [sum_p_lotteryAuction ha hab hkn ℓ]
    refine Integrable.of_bound (C := n * b)
      ((measurable_lotPay hab).stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    refine (norm_integral_le_of_norm_le_const (C := n * b) (Eventually.of_forall fun ω => ?_)).trans
      (by simp)
    have := lotPay_mem (k := k) ha hab ω v
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  have h2 : Integrable (fun v : Fin n → ℝ => topSum k v) μ := by
    refine Integrable.of_bound (measurable_topSum k).aestronglyMeasurable (max |k * a| |k * b|) ?_
    filter_upwards [hμ.ae_box] with v hv
    have := topSum_mem_Icc hv hkn
    exact abs_le_max_abs_abs this.1 this.2
  unfold lossJ RevJ benchJ
  rw [eexp_of_integrable h1, ← EReal.coe_sub, EReal.coe_eq_coe_iff, ← integral_const_mul,
    ← integral_sub (h2.const_mul lam) h1,
    integral_congr_ae (hμ.ae_box.mono fun v hv => H.profile_layers (lam := lam) ha hab hkn hv)]
  have hconv : ∀ v : Fin n → ℝ, (∫ t in a..b,
      levelφ n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (cnt (Ioi t) v)) = ∫ t in Set.Ioo a b,
      levelφ n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (cnt (Ioi t) v) := fun v => by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  simp_rw [hconv]
  have h3 := H.integrable_levelφ (n := n) (k := k) (lam := lam) hab μ
  rw [integral_add (integrable_const _) h3.integral_prod_left, integral_integral_swap h3]
  simp

/-- **From (A-10) to the loss.** If at almost every price level the tail of `F₀` is an
interior maximizer of `ℓ_t`, or the level precedes all thresholds and the tail is one, then no
positively dependent law gives the lottery a larger loss than i.i.d. draws from `F₀`. -/
theorem lossJ_le_of_levels (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k < n) (hlam : 0 ≤ lam)
    {F₀ : Measure ℝ} (hF₀ : IsLaw a b F₀)
    (hmax : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      (tail F₀ t = 1 ∧ gV t = 0 ∧ gP t = 0 ∧ ℓ.cdf t = 0) ∨
      (tail F₀ t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1,
        ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) q ≤
          ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F₀ t)))
    {μ : Measure (Fin n → ℝ)} (hμ : IsJointLaw n a b μ) (hd : PositivelyDependent μ) :
    lossJ lam (lotteryAuction ha hab hkn.le ℓ).toMechanism μ ≤
      lossJ lam (lotteryAuction ha hab hkn.le ℓ).toMechanism (iid n F₀) := by
  haveI := hμ.prob
  haveI := hF₀.prob
  rw [H.lossJ_lottery ha hab hkn.le hμ, H.lossJ_lottery ha hab hkn.le (isJointLaw_iid hF₀),
    EReal.coe_le_coe_iff]
  refine add_le_add le_rfl (integral_mono_ae
    (H.integrable_levelφ (n := n) (k := k) (lam := lam) hab μ).integral_prod_right
    (H.integrable_levelφ (n := n) (k := k) (lam := lam) hab (iid n F₀)).integral_prod_right ?_)
  filter_upwards [hmax, ae_restrict_mem measurableSet_Ioo] with t h ht
  have e0 : ∫ v, levelφ n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (cnt (Ioi t) v) ∂(iid n F₀) =
      ell n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (tail F₀ t) := by
    rw [integral_cnt F₀ measurableSet_Ioi, binE_levelφ]; rfl
  change ∫ v, levelφ n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (cnt (Ioi t) v) ∂μ ≤
    ∫ v, levelφ n k lam (t * gV t) ((t - a) * gP t) (ℓ.cdf t) (cnt (Ioi t) v) ∂(iid n F₀)
  rw [e0]
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rw [h1, h2, h3, h4]
    have e1 : ell n k lam (t * 0) ((t - a) * 0) 0 1 = lam * k := by
      simp only [ell, mul_zero, sub_zero, zero_mul, A_one hkn.le]
    rw [e1]
    have hle : ∀ v : Fin n → ℝ, levelφ n k lam (t * 0) ((t - a) * 0) 0 (cnt (Ioi t) v) ≤ lam * k := by
      intro v
      simp only [levelφ, mul_zero, sub_zero, zero_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right _ _) hlam
    have hi : Integrable (fun v => levelφ n k lam (t * 0) ((t - a) * 0) 0 (cnt (Ioi t) v)) μ :=
      Integrable.of_bound ((measurable_from_nat (f := levelφ n k lam (t * 0) ((t - a) * 0) 0)).comp
        (measurable_cnt measurableSet_Ioi)).aestronglyMeasurable _
        (Eventually.of_forall fun v => abs_comp_cnt_le _ _ v)
    calc _ ≤ ∫ _v, lam * k ∂μ := integral_mono hi (integrable_const _) hle
      _ = _ := by simp
  · rw [← binE_levelφ]
    refine dep_level hd h1.1 h1.2 (fun z hz => ?_) (levelφ_consecutive hkn
      (mul_nonneg (by linarith [ht.1]) (H.nnP t)) (cdf_mem (ℓ := ℓ) t).1)
    rw [binE_levelφ, binE_levelφ]; exact h2 z hz

end Lottery.HasDensities

end RMUA
