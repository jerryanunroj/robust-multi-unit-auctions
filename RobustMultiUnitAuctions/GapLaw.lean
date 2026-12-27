import RobustMultiUnitAuctions.CapAvg

/-!
# Reserve classes, the no-reserve auction and the law `F_{p,s}` (Section 5)
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam p s : ℝ}

/-! ### The three reserve classes -/

/-- `𝓜_rand`: draw one reserve in `[a,b]` independently of the bids and run `Vick(s)`. A reserve law is
a lottery that never uses the pooling format. -/
def randReserve (n k : ℕ) (a b : ℝ) : Set (Mechanism n k a b) :=
  {M | ∃ (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b), ℓ.KP = 0 ∧
    M = (lotteryAuction ha hab hkn ℓ).toMechanism}

/-- `𝓜_det`: a reserve fixed in advance. -/
def detReserve (n k : ℕ) (a b : ℝ) : Set (Mechanism n k a b) :=
  {M | ∃ (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b), ℓ.KP = 0 ∧
    (∃ s ∈ Set.Icc a b, ℓ.KV = Measure.dirac s) ∧ M = (lotteryAuction ha hab hkn ℓ).toMechanism}

/-- The class consisting of the no-reserve auction `Vick(a)`. -/
def noReserve (n k : ℕ) (a b : ℝ) : Set (Mechanism n k a b) :=
  {M | ∃ (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (ℓ : Lottery a b), ℓ.KP = 0 ∧
    ℓ.KV = Measure.dirac a ∧ M = (lotteryAuction ha hab hkn ℓ).toMechanism}

/-- The lottery that always uses `Vick(s)`. -/
noncomputable def fixedLottery (s : ℝ) (hs : s ∈ Set.Icc a b) : Lottery a b where
  KV := Measure.dirac s
  KP := 0
  prob := by rw [add_zero]; infer_instance
  supp := by rw [add_zero, Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hs.1, hs.2]

/-- `Vick(s)` as a mechanism. -/
noncomputable def vick (n k : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (s : ℝ) (hs : s ∈ Set.Icc a b) :
    CoinMechanism n k a b := lotteryAuction ha hab hkn (fixedLottery s hs)

theorem noReserve_subset : noReserve n k a b ⊆ detReserve n k a b := by
  rintro M ⟨ha, hab, hkn, ℓ, h1, h2, h3⟩
  exact ⟨ha, hab, hkn, ℓ, h1, ⟨a, ⟨le_rfl, hab⟩, h2⟩, h3⟩

theorem detReserve_subset : detReserve n k a b ⊆ randReserve n k a b := by
  rintro M ⟨ha, hab, hkn, ℓ, h1, -, h3⟩; exact ⟨ha, hab, hkn, ℓ, h1, h3⟩

/-- A winner of the top-`k` contest has at most `k-1` strictly higher rivals. -/
theorem randReserve_subset (hk : 1 ≤ k) : randReserve n k a b ⊆ standard n k a b := by
  rintro M ⟨ha, hab, hkn, ℓ, h1, rfl⟩
  intro v _ i hi
  change (ℓ.coinLaw.prod (permLaw n)).real {ω | lotteryWins k ω v i} = 0
  have hw : ∀ (s : ℝ) (π : Equiv.Perm (Fin n)), ¬ vickWins k s π v i := by
    intro s π h2
    rw [lt_ordStat_iff _ hk hkn] at hi
    unfold vickWins at h2
    classical
    have h3 : (Finset.univ.filter fun j => v j ∈ Ioi (v i)) ⊆
        (Finset.univ.filter fun j => s ≤ v j ∧ beats v π j i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioi] at hj ⊢
      exact ⟨h2.1.trans hj.le, Or.inl hj⟩
    have h4 := Finset.card_le_card h3
    have h5 : cnt (Ioi (v i)) v = #(Finset.univ.filter fun j => v j ∈ Ioi (v i)) := by unfold cnt; congr
    have h6 := h2.2
    rw [h5] at hi
    have : #(Finset.univ.filter fun j => s ≤ v j ∧ beats v π j i) < k := by convert h6
    omega
  have h0 : ∀ᵐ z ∂ℓ.coinLaw, z.1 = false := by
    unfold Lottery.coinLaw
    rw [h1, Measure.map_zero, add_zero]
    have hm : Measurable fun s : ℝ => (false, s) := measurable_const.prodMk measurable_id
    exact (ae_map_iff (f := fun s : ℝ => (false, s)) (p := fun z : Bool × ℝ => z.1 = false)
      hm.aemeasurable (measurable_fst (measurableSet_singleton false))).2 (Eventually.of_forall fun _ => rfl)
  rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0] with ω hω h2
  refine hw ω.1.2 ω.2 ?_
  simpa [lotteryWins, hω] using h2

/-! ### Loss of a reserve law -/

theorem lotLoss_reserve (ℓ : Lottery a b) (h : ℓ.KP = 0) (F : Measure ℝ) :
    lotLoss n k a b lam ℓ F = lam * Bench n k F - ∫ s, RV n k b F s ∂ℓ.KV := by
  unfold lotLoss; rw [h]; simp

theorem reserve_prob (ℓ : Lottery a b) (h : ℓ.KP = 0) : IsProbabilityMeasure ℓ.KV := by
  have := ℓ.prob; rwa [h, add_zero] at this

/-- Equation (8). -/
theorem Rev_vick (ha : 0 ≤ a) (hab : a ≤ b) (hkn : k ≤ n) (hs : s ∈ Set.Icc a b) {F : Measure ℝ}
    (hF : IsLaw a b F) : Rev (vick n k ha hab hkn s hs).toMechanism F =
      ((s * A n k (wtail F s) + ∫ t in s..b, C n k (tail F t) : ℝ) : EReal) := by
  unfold vick Rev
  rw [eexp_of_integrable (integrable_sum_p_lottery ha hab hkn _ hF), revenue_lottery ha hab hkn _ hF,
    EReal.coe_eq_coe_iff]
  simp only [fixedLottery, integral_zero_measure, add_zero, integral_dirac]; rfl

theorem integrable_RV (ℓ : Lottery a b) {F : Measure ℝ} [IsProbabilityMeasure F] :
    Integrable (fun s => RV n k b F s) ℓ.KV := by
  have jV : Integrable (fun s => s * A n k (wtail F s)) ℓ.KV := by
    simpa using integrable_wtail_comp ℓ.suppV F (continuous_A (n := n) (k := k)) 0
  exact jV.add (integrable_tail_integral ℓ.suppV F)

/-- Against any law, no reserve distribution earns more than the best reserve. If it earns that much,
almost every reserve it draws is a best one. -/
theorem reserve_le (ℓ : Lottery a b) (h : ℓ.KP = 0) {F : Measure ℝ} [IsProbabilityMeasure F] {R : ℝ}
    (hR : ∀ s ∈ Set.Icc a b, RV n k b F s ≤ R) :
    lam * Bench n k F - R ≤ lotLoss n k a b lam ℓ F ∧
      (lotLoss n k a b lam ℓ F = lam * Bench n k F - R → ∀ᵐ s ∂ℓ.KV, RV n k b F s = R) := by
  haveI := reserve_prob ℓ h
  have hi := integrable_RV (n := n) (k := k) ℓ (F := F)
  have hle : ∀ᵐ s ∂ℓ.KV, RV n k b F s ≤ R := ℓ.suppV.mono hR
  rw [lotLoss_reserve ℓ h]
  have h1 := integral_mono_ae hi (integrable_const R) hle
  simp only [integral_const, probReal_univ, one_smul] at h1
  refine ⟨by linarith, fun he => ?_⟩
  exact (integral_eq_iff_of_ae_le hi (integrable_const R) hle).1 (by simp; linarith)

/-! ### The law `F_{p,s}` -/

/-- `F_{p,s}`: probability `1-p` at `a` and, with probability `p`, a draw from the equal-revenue law
starting at `s`. -/
noncomputable def gapLaw (a p s : ℝ) : Measure ℝ := mix (1 - p) (erLaw s 0) a

/-- The benchmark `Ŵ(y,π)` in (C-6). -/
noncomputable def Wd (n k : ℕ) (a y p : ℝ) : ℝ :=
  A n k y + n * a * L n k p + n * y * (I n k y - I n k p)

section gap
variable (ha : a ≤ s) (hs0 : 0 < s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
include ha hs0 hs1 hp0 hp1

theorem isLaw_er0 : IsLaw a 1 (erLaw s 0) := isLaw_erLaw hs0 hs1 zero_lt_one (by unfold erU; linarith)

theorem isLaw_gap : IsLaw a 1 (gapLaw a p s) :=
  isLaw_mix (isLaw_er0 ha hs0 hs1 hp0 hp1) ⟨le_rfl, ha.trans hs1⟩ (by linarith) (by linarith)

theorem tail_gap {t : ℝ} (ht : a ≤ t) : tail (gapLaw a p s) t = p * tail (erLaw s 0) t := by
  unfold gapLaw
  rw [tail_mix (isLaw_er0 ha hs0 hs1 hp0 hp1) (by linarith) (by linarith), if_neg (not_lt.2 ht)]; ring

/-- The tail is constant at `p` in the gap. -/
theorem tail_gap_low {t : ℝ} (ht : a ≤ t) (hts : t < s) : tail (gapLaw a p s) t = p := by
  have e : erU s 0 = s := by unfold erU; ring
  rw [tail_gap ha hs0 hs1 hp0 hp1 ht, tail_erLaw_low hs0 hs1 zero_lt_one (by rw [e]; exact hts.le)
    (hts.trans_le hs1), mul_one]

/-- The tail is `y/t` above the gap, with `y=ps`. -/
theorem tail_gap_high {t : ℝ} (ht : s ≤ t) (ht1 : t < 1) : tail (gapLaw a p s) t = p * s / t := by
  have e : erU s 0 = s := by unfold erU; ring
  rw [tail_gap ha hs0 hs1 hp0 hp1 (ha.trans ht), tail_erLaw_high hs0 hs1 zero_lt_one (by rw [e]; exact ht) ht1]
  ring

theorem gap_real {S : Set ℝ} (hS : MeasurableSet S) :
    (gapLaw a p s).real S = p * (erLaw s 0).real S + (1 - p) * S.indicator (fun _ => 1) a := by
  unfold gapLaw
  rw [mix_real (isLaw_er0 ha hs0 hs1 hp0 hp1) (by linarith) (by linarith) hS]; ring

theorem gap_atom_one (ha1 : a < 1) : (gapLaw a p s).real {1} = p * s := by
  rw [gap_real ha hs0 hs1 hp0 hp1 (measurableSet_singleton 1), erLaw_atom hs0 hs1 zero_lt_one]
  simp [ha1.ne]

theorem gap_atom_floor (ha1 : a < 1) : (gapLaw a p s).real {a} = 1 - p := by
  rw [gap_real ha hs0 hs1 hp0 hp1 (measurableSet_singleton a), erLaw_singleton hs0 hs1 zero_lt_one ha1.ne]
  simp

theorem wtail_gap_low {t : ℝ} (ht : a < t) (hts : t ≤ s) : wtail (gapLaw a p s) t = p := by
  have e : erU s 0 = s := by unfold erU; ring
  have h1 : wtail (erLaw s 0) t = 1 := wtail_eq_one_of_le (isLaw_erLaw hs0 hs1 zero_lt_one e.ge) hts
  unfold wtail at h1 ⊢
  rw [gap_real ha hs0 hs1 hp0 hp1 measurableSet_Ici, h1]; simp [ht]

theorem wtail_gap_high {t : ℝ} (hat : a < t) (ht : s ≤ t) (ht1 : t ≤ 1) :
    wtail (gapLaw a p s) t = p * s / t := by
  have e : erU s 0 = s := by unfold erU; ring
  have h1 : wtail (erLaw s 0) t = s / t := by
    rw [wtail_erLaw hs0 hs1 zero_lt_one ⟨by rw [e]; exact ht, ht1⟩, qs]; simp
  unfold wtail at h1 ⊢
  rw [gap_real ha hs0 hs1 hp0 hp1 measurableSet_Ici, h1]; simp [hat]; ring

theorem integral_gap_high {φ : ℝ → ℝ} {t : ℝ} (ht : s ≤ t) (ht1 : t ≤ 1) :
    ∫ z in t..1, φ (tail (gapLaw a p s) z) = ∫ z in t..1, φ (p * s / (z - 0)) := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ht1]
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with z hz1 hz
  rw [tail_gap_high ha hs0 hs1 hp0 hp1 (ht.trans hz.1.le) (lt_of_le_of_ne hz.2 hz1), sub_zero]

theorem integral_gap_low {φ : ℝ → ℝ} {t : ℝ} (ht : a ≤ t) (hts : t ≤ s) :
    ∫ z in t..s, φ (tail (gapLaw a p s) z) = (s - t) * φ p := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => φ p)]
  · simp
  · rw [uIoc_of_le hts]
    filter_upwards [Measure.ae_ne volume s] with z hz1 hz
    rw [tail_gap_low ha hs0 hs1 hp0 hp1 (ht.trans hz.1.le) (lt_of_le_of_ne hz.2 hz1)]

/-- The benchmark `Ŵ` in (C-6). -/
theorem Bench_gap (hkn : k ≤ n) (hn : 1 ≤ n) : Bench n k (gapLaw a p s) = Wd n k a (p * s) p := by
  have hF := isLaw_gap ha hs0 hs1 hp0 hp1
  haveI := hF.prob
  have i := fun x y => intervalIntegrable_comp_tail (gapLaw a p s) (continuous_A (n := n) (k := k)) x y
  rw [Bench_eq hF (ha.trans hs1) hkn, ← intervalIntegral.integral_add_adjacent_intervals (i a s) (i s 1),
    integral_gap_low ha hs0 hs1 hp0 hp1 (φ := A n k) le_rfl ha,
    integral_gap_high ha hs0 hs1 hp0 hp1 (φ := A n k) le_rfl hs1,
    integral_A_ratio (mul_pos hp0 hs0) hs0 hs1]
  have e1 : p * s / (1 - 0) = p * s := by ring
  have e2 : p * s / (s - 0) = p := by rw [sub_zero]; field_simp
  rw [e1, e2, Wd]
  linear_combination (-a) * n_mul_L (k := k) hkn hn p

theorem integral_C_gap {t : ℝ} (ht : s ≤ t) (ht1 : t ≤ 1) :
    ∫ z in t..1, C n k (tail (gapLaw a p s) z) = A n k (p * s) - t * A n k (p * s / t) := by
  rw [integral_gap_high ha hs0 hs1 hp0 hp1 (φ := C n k) ht ht1, integral_C_ratio (hs0.trans_le ht) ht1]
  simp

/-- Every reserve in `[s,1]` above the floor earns `A(y)`. -/
theorem RV_gap_high {t : ℝ} (hat : a < t) (ht : s ≤ t) (ht1 : t ≤ 1) :
    RV n k 1 (gapLaw a p s) t = A n k (p * s) := by
  rw [RV, wtail_gap_high ha hs0 hs1 hp0 hp1 hat ht ht1, integral_C_gap ha hs0 hs1 hp0 hp1 ht ht1]; ring

theorem integral_C_gap_low {t : ℝ} (ht : a ≤ t) (hts : t ≤ s) :
    ∫ z in t..1, C n k (tail (gapLaw a p s) z) = (s - t) * C n k p + (A n k (p * s) - s * A n k p) := by
  have hF := isLaw_gap ha hs0 hs1 hp0 hp1
  haveI := hF.prob
  have i := fun x y => intervalIntegrable_comp_tail (gapLaw a p s) (continuous_C (n := n) (k := k)) x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (i t s) (i s 1),
    integral_gap_low ha hs0 hs1 hp0 hp1 (φ := C n k) ht hts, integral_C_gap ha hs0 hs1 hp0 hp1 le_rfl hs1]
  have e2 : p * s / s = p := by field_simp
  rw [e2]

/-- Inside the gap revenue increases at rate `A(p)-C(p)`. -/
theorem RV_gap_low {t : ℝ} (ht : a < t) (hts : t ≤ s) :
    RV n k 1 (gapLaw a p s) t = A n k (p * s) - (s - t) * (A n k p - C n k p) := by
  rw [RV, wtail_gap_low ha hs0 hs1 hp0 hp1 ht hts, integral_C_gap_low ha hs0 hs1 hp0 hp1 ht.le hts]; ring

/-- Equation (C-4). -/
theorem RV_gap_floor (hk : 1 ≤ k) (hkn : k < n) : RV n k 1 (gapLaw a p s) a =
    A n k (p * s) + n * D n k p * (a * gg n k p - p * s) := by
  have hF := isLaw_gap ha hs0 hs1 hp0 hp1
  rw [RV, wtail_eq_one_of_le hF le_rfl, A_one hkn.le, integral_C_gap_low ha hs0 hs1 hp0 hp1 le_rfl ha]
  have h1 := A_sub_C (n := n) (k := k) p
  have h2 := n_mul_L (k := k) hkn.le (by omega) p
  have h3 : D n k p * gg n k p = p * D n k p + L n k p := by
    rcases eq_or_lt_of_le hp1 with h | h
    · rw [h, D_one hkn, L_one]; ring
    · have := (D_pos (n := n) hk hp0.le h).ne'
      unfold gg; field_simp
  linear_combination (a - s) * h1 - a * h2 - n * a * h3

/-- All reserves together: the best revenue against `F_{p,s}` is `A(y)+nD(p)[ag(p)-y]` whenever the
bracket is nonnegative. -/
theorem RV_gap_le (hk : 1 ≤ k) (hkn : k < n)
    (h0 : 0 ≤ n * D n k p * (a * gg n k p - p * s)) {t : ℝ}
    (ht : t ∈ Set.Icc a 1) : RV n k 1 (gapLaw a p s) t ≤
      A n k (p * s) + n * D n k p * (a * gg n k p - p * s) := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, RV_gap_floor ha hs0 hs1 hp0 hp1 hk hkn]
  rcases le_total s t with h1 | h1
  · rw [RV_gap_high ha hs0 hs1 hp0 hp1 h h1 ht.2]; linarith
  · rw [RV_gap_low ha hs0 hs1 hp0 hp1 h h1]
    have := C_le_A (n := n) (k := k) hp0.le hp1
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 this)]

end gap

/-! ### No reserve -/

/-- The no-reserve loss as a function of the tail. -/
theorem lotLoss_noReserve (ha1 : a ≤ 1) (hkn : k ≤ n) {ℓ : Lottery a 1} (h : ℓ.KP = 0)
    (hV : ℓ.KV = Measure.dirac a) {F : Measure ℝ} (hF : IsLaw a 1 F) :
    lotLoss n k a 1 lam ℓ F = k * a * (lam - 1) + ∫ t in a..1, B n k lam (tail F t) := by
  haveI := hF.prob
  rw [lotLoss_reserve ℓ h, hV, integral_dirac, RV, wtail_eq_one_of_le hF le_rfl, A_one hkn,
    Bench_eq hF ha1 hkn]
  unfold B
  rw [intervalIntegral.integral_sub ((intervalIntegrable_comp_tail F continuous_A a 1).const_mul lam)
    (intervalIntegrable_comp_tail F continuous_C a 1), intervalIntegral.integral_const_mul]
  ring

/-- `V_a(λ,a)` of (12). -/
noncomputable def Va (n k : ℕ) (lam a : ℝ) : ℝ :=
  k * a * (lam - 1) + (1 - a) * B n k lam (pZero n k lam)

/-- The two-point law: probability `p` at one and `1-p` at `a`. -/
theorem gapLaw_one_eq (a p : ℝ) : gapLaw a p 1 =
    ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac a := by
  unfold gapLaw mix erLaw
  have : erU 1 0 = 1 := by unfold erU; ring
  rw [this]; simp

/-- **The no-reserve auction**: for `0≤a<1`, the loss of `Vick(a)` is at most `V_a`, with equality only
at the two-point law that puts `π₀` at one and `1-π₀` at `a`. -/
theorem noReserve_worst (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam) (ha1 : a < 1)
    {ℓ : Lottery a 1} (h : ℓ.KP = 0) (hV : ℓ.KV = Measure.dirac a) {F : Measure ℝ} (hF : IsLaw a 1 F) :
    lotLoss n k a 1 lam ℓ F ≤ Va n k lam a ∧
      (lotLoss n k a 1 lam ℓ F = Va n k lam a ↔ F = gapLaw a (pZero n k lam) 1) := by
  haveI := hF.prob
  have hp := pZero_spec hk hkn hlam
  have hB : Continuous (B n k lam) := (continuous_A.const_mul _).sub continuous_C
  have hG := isLaw_gap ha1.le one_pos le_rfl hp.1.1 hp.1.2.le
  have i1 := intervalIntegrable_comp_tail F hB a 1
  have hle : ∀ t, B n k lam (tail F t) ≤ B n k lam (pZero n k lam) := fun t => B_le hk hkn hlam (tail_mem F t)
  have e : Va n k lam a = k * a * (lam - 1) + ∫ _t in a..1, B n k lam (pZero n k lam) := by simp [Va]
  rw [lotLoss_noReserve ha1.le hkn.le h hV hF, e]
  have h1 := intervalIntegral.integral_mono_on ha1.le i1 intervalIntegrable_const fun t _ => hle t
  refine ⟨by linarith, fun heq => ?_, fun hFe => ?_⟩
  · refine law_ext_ae hF hG ?_
    have h2 : ∫ t in a..1, B n k lam (tail F t) = ∫ _t in a..1, B n k lam (pZero n k lam) := by linarith
    rw [intervalIntegral.integral_of_le ha1.le, intervalIntegral.integral_of_le ha1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h2
    have h3 := (integral_eq_iff_of_ae_le ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le).1 i1)
      (integrable_const _) (Eventually.of_forall hle)).1 h2
    filter_upwards [h3, ae_restrict_mem measurableSet_Ioo] with t ht ht1
    rw [tail_gap_low ha1.le one_pos le_rfl hp.1.1 hp.1.2.le ht1.1.le ht1.2]
    by_contra hne
    exact (B_lt hk hkn hlam (tail_mem F t) hne).ne ht
  · subst hFe
    rw [integral_gap_low ha1.le one_pos le_rfl hp.1.1 hp.1.2.le (φ := B n k lam) le_rfl ha1.le]
    simp

end RMUA
