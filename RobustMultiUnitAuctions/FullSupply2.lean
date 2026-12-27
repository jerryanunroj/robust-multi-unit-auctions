import RobustMultiUnitAuctions.FullSupply

/-!
# Enough units for everyone, continued (the case `k=n`)

Payments of the random price, uniqueness of the certifying law, fixed prices, no reserve, and ratios.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam α q x p s t z : ℝ}

/-! ### What a buyer pays -/

theorem vickWins_full (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    vickWins n s π v i ↔ s ≤ v i := by
  classical
  unfold vickWins
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have : #{j | s ≤ v j ∧ beats v π j i} < #(Finset.univ : Finset (Fin n)) := Finset.card_lt_card
    (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ i, by simp [beats_irrefl]⟩)
  simpa using this

theorem critPay_full (hs : s ∈ Set.Icc a b) (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (i : Fin n) :
    critPay a b (vickWins n s π) v i = if s ≤ v i then s else 0 := by
  classical
  unfold critPay
  simp only [vickWins_full, Function.update_self]
  split_ifs with h
  · have : {t | t ∈ Set.Icc a b ∧ s ≤ t} = Set.Icc s b := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [this, csInf_Icc hs.2]
  · rfl

/-- With `k=n`, a random reserve is a common random posted price: a buyer pays the price if her value is
at least the price. -/
theorem pay_full (ha : 0 ≤ a) (hab : a ≤ b) (ℓ : Lottery a b) (h : ℓ.KP = 0) (v : Fin n → ℝ) (i : Fin n) :
    (lotteryAuction ha hab (le_refl n) ℓ).toMechanism.p v i = ∫ s, (if s ≤ v i then s else 0) ∂ℓ.KV := by
  change ∫ ω, critPay a b (lotteryWins n ω) v i ∂(ℓ.coinLaw.prod (permLaw n)) = _
  set g : Bool × ℝ → ℝ := fun z => if z.2 ≤ v i then z.2 else 0
  have hg : Measurable g :=
    Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_snd measurable_const
  have hs : ∀ᵐ z ∂ℓ.coinLaw, z.1 = false ∧ z.2 ∈ Set.Icc a b := by
    unfold Lottery.coinLaw
    rw [h, Measure.map_zero, add_zero]
    have hm : Measurable fun s : ℝ => (false, s) := measurable_const.prodMk measurable_id
    exact (ae_map_iff (f := fun s : ℝ => (false, s)) (p := fun z : Bool × ℝ => z.1 = false ∧ z.2 ∈ Set.Icc a b)
      hm.aemeasurable ((measurable_fst (measurableSet_singleton false)).inter
        (measurable_snd measurableSet_Icc))).2 (ℓ.suppV.mono fun s hs => ⟨rfl, hs⟩)
  have h1 : ∫ ω, critPay a b (lotteryWins n ω) v i ∂(ℓ.coinLaw.prod (permLaw n)) =
      ∫ ω, g ω.1 ∂(ℓ.coinLaw.prod (permLaw n)) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with ω hω
    obtain ⟨⟨f, s⟩, π⟩ := ω
    obtain ⟨h1, h2⟩ := hω
    simp only at h1 h2
    subst h1
    rw [lotteryWins_false]
    exact critPay_full h2 π i
  have hgi : Integrable g ℓ.coinLaw := by
    refine Integrable.of_bound hg.aestronglyMeasurable b ?_
    filter_upwards [hs] with z hz
    simp only [g]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (ha.trans hz.2.1)]; exact hz.2.2
    · simpa using ha.trans hab
  rw [h1, integral_fun_fst (f := g), probReal_univ, one_smul, ℓ.integral_coinLaw hgi, h]
  simp [g]

/-- **Payment under the random price for `k=n`.** A buyer of value `v≥x` pays `x(1+λ log x)+λ(v-x)` in expectation. -/
theorem price_payment (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) (v : Fin n → ℝ) (i : Fin n)
    (hv : v i ∈ Set.Icc (xFull lam a) 1) :
    (lotteryAuction ha0 ha1.le (le_refl n) (priceLottery (a := a) (xFull_mem hlam ha1).1
      (xFull_mem hlam ha1).2.1 hlam (xFull_mem hlam ha1).2.2.2 (xFull_mem hlam ha1).2.2.1)).toMechanism.p v i =
      xFull lam a * (1 + lam * Real.log (xFull lam a)) + lam * (v i - xFull lam a) := by
  obtain ⟨hx, hx1, hdx, hK⟩ := xFull_mem hlam ha1
  rw [pay_full ha0 ha1.le _ rfl]
  have hm : Measurable fun s : ℝ => if s ≤ v i then s else 0 :=
    Measurable.ite measurableSet_Iic measurable_id measurable_const
  have h1 := (integral_priceLaw hx hx1 hlam hK hm (M := 1) fun s hs => by
    split_ifs
    · rw [abs_of_nonneg (hx.le.trans hs.1)]; exact hs.2
    · simp).2
  change ∫ s, (if s ≤ v i then s else 0) ∂(priceLaw lam (xFull lam a)) = _
  rw [h1, if_pos hv.1]
  have h2 : ∫ s in (xFull lam a)..1, lam / s * (if s ≤ v i then s else 0) =
      ∫ s in (xFull lam a)..(v i), lam := by
    rw [intervalIntegral.integral_of_le hx1.le, intervalIntegral.integral_of_le hv.1]
    have h3 : ∀ s ∈ Set.Ioc (xFull lam a) 1, lam / s * (if s ≤ v i then s else 0) =
        (Iic (v i)).indicator (fun _ => lam) s := fun s hs => by
      have := (hx.trans hs.1).ne'
      unfold Set.indicator; simp only [Set.mem_Iic]; split_ifs
      · field_simp
      · simp
    rw [setIntegral_congr_fun measurableSet_Ioc h3, setIntegral_indicator measurableSet_Iic]
    congr 2
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hv.2⟩, h.2⟩⟩
  rw [h2, intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### Uniqueness of the certifying law -/

/-- `z(λ-1-λ log z)` is uniquely maximized over `z∈[a,1]`, `z>0`, at `x`. -/
theorem phi_lt (hlam : 0 < lam) (ha1 : a < 1) (hz0 : 0 < z) (haz : a ≤ z) (hne : z ≠ xFull lam a) :
    z * (lam - 1 - lam * Real.log z) <
      xFull lam a * (lam - 1 - lam * Real.log (xFull lam a)) := by
  set e := Real.exp (-1 / lam)
  have he : 0 < e := Real.exp_pos _
  have hle : lam * Real.log e = -1 := by rw [Real.log_exp]; field_simp
  have key : ∀ y : ℝ, 0 < y → y * (lam - 1 - lam * Real.log y) = lam * (y * (1 + Real.log e - Real.log y)) :=
    fun y _ => by linear_combination -y * hle
  have hx := (xFull_mem hlam ha1).1
  rw [key z hz0, key _ hx]
  refine mul_lt_mul_of_pos_left ?_ hlam
  have hlog : ∀ y : ℝ, 0 < y → y ≠ z → Real.log y - Real.log z < y / z - 1 := fun y hy hyz => by
    rw [← Real.log_div hy.ne' hz0.ne']
    exact Real.log_lt_sub_one_of_pos (div_pos hy hz0) fun h => hyz ((div_eq_one_iff_eq hz0.ne').1 h)
  rcases max_cases a e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hxd : xFull lam a = a := h1
    rw [hxd] at hne hx ⊢
    have h3 := hlog a hx (Ne.symm hne)
    have h4 : Real.log e ≤ Real.log a := Real.log_le_log he h2
    have h5 : z * (a / z) = a := by field_simp
    have h6 := mul_lt_mul_of_pos_left h3 hz0
    have h7 : z * (Real.log e - Real.log a) ≤ a * (Real.log e - Real.log a) :=
      mul_le_mul_of_nonpos_right haz (by linarith)
    nlinarith
  · have hxe : xFull lam a = e := h1
    rw [hxe] at hne ⊢
    have h3 := hlog e he (Ne.symm hne)
    have h5 : z * (e / z) = e := by field_simp
    have h6 := mul_lt_mul_of_pos_left h3 hz0
    nlinarith

theorem wtail_floor {F : Measure ℝ} (hF : IsLaw a 1 F) : wtail F a = 1 := wtail_eq_one_of_le hF le_rfl

/-- **The equal-revenue law is the unique marginal that certifies the value against all sellers**; fixed
prices already suffice. -/
theorem certifying_law_unique (hn : 1 ≤ n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1) {F : Measure ℝ}
    (hF : IsLaw a 1 F)
    (h : ∀ M ∈ detReserve n n a 1, ((Vfull n lam a : ℝ) : EReal) ≤ loss lam M F) :
    F = erLaw (xFull lam a) 0 := by
  haveI := hF.prob
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hx, hx1, hdx, -⟩ := xFull_mem hlam ha1
  set x := xFull lam a with hxdef
  set v := x * (lam - 1 - lam * Real.log x) with hv
  have hV : Vfull n lam a = n * v := by rw [hv, hxdef]; unfold Vfull; ring
  set m := a + ∫ t in a..1, tail F t with hm
  set R := lam * m - v
  have h1 : ∀ s ∈ Set.Icc a 1, s * wtail F s ≤ R := fun s hs => by
    have h2 := h _ (mem_detReserve_iff.2 ⟨ha0, ha1.le, le_rfl, s, hs, rfl⟩)
    unfold vick at h2
    rw [loss_lottery ha0 _ le_rfl _ lam hF, lotLoss_fixed, EReal.coe_le_coe_iff, Bench_full hn hF ha1.le,
      RV_full hn, hV, ← hm] at h2
    have h3 : (n : ℝ) * (s * wtail F s) ≤ n * R := by simp only [R]; linarith
    exact le_of_mul_le_mul_left h3 hn0
  have hRd : a ≤ R := by have := h1 a ⟨le_rfl, ha1.le⟩; rwa [wtail_floor hF, mul_one] at this
  set z := min R 1
  have hz1 : z ≤ 1 := min_le_right _ _
  have haz : a ≤ z := le_min hRd ha1.le
  have hzt : ∀ s ∈ Set.Icc a 1, s * wtail F s ≤ z := fun s hs => le_min (h1 s hs)
    (mul_le_one₀ hs.2 (wtail_nonneg F s) (wtail_le_one F s))
  have hvR : v = lam * m - R := by simp only [R]; ring
  have hz0 : 0 < z := by
    rcases eq_or_lt_of_le (ha0.trans haz) with h2 | h2
    · exfalso
      have ha : a = 0 := le_antisymm (haz.trans h2.ge) ha0
      have h3 : ∫ t in a..1, tail F t = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
        · simp
        · refine Eventually.of_forall fun t ht => ?_
          rw [uIoc_of_le ha1.le] at ht
          have h4 := hzt t ⟨ht.1.le, ht.2⟩
          rw [← h2] at h4
          have h5 : wtail F t ≤ 0 := by
            by_contra hc
            exact absurd h4 (not_le.2 (mul_pos (ha0.trans_lt ht.1) (not_le.1 hc)))
          exact le_antisymm ((tail_le_wtail F t).trans h5) (tail_nonneg F t)
      have h6 : v = - R := by rw [hvR, hm, h3, ha]; ring
      have h7 : 0 < v := by
        have hxe : x = Real.exp (-1 / lam) := by
          rw [hxdef]; unfold xFull; rw [ha]; exact max_eq_right (Real.exp_pos _).le
        have hle : lam * Real.log x = -1 := by rw [hxe, Real.log_exp]; field_simp
        rw [hv, hle]; nlinarith
      linarith [ha0.trans hRd]
    · exact h2
  have hG := isLaw_erLaw (a := a) hz0 hz1 one_pos (by unfold erU; linarith)
  haveI := hG.prob
  have hle : ∀ t ∈ Set.Ico a 1, tail F t ≤ tail (erLaw z 0) t := fun t ht => by
    rw [tail_erLaw hz0 hz1 one_pos, if_pos ht.2]
    have hu : erU z 0 = z := by unfold erU; ring
    rw [hu, sub_zero, sub_zero, one_mul]
    rcases le_total t z with h2 | h2
    · rw [max_eq_right h2, div_self hz0.ne']; exact tail_le_one F t
    · rw [max_eq_left h2, le_div_iff₀ (hz0.trans_le h2), mul_comm]
      exact (mul_le_mul_of_nonneg_left (tail_le_wtail F t) (hz0.le.trans h2)).trans (hzt t ⟨ht.1, ht.2.le⟩)
  have i1 := intervalIntegrable_comp_tail F (g := id) continuous_id a 1
  have i2 := intervalIntegrable_comp_tail (erLaw z 0) (g := id) continuous_id a 1
  simp only [id] at i1 i2
  have hmz : a + ∫ t in a..1, tail (erLaw z 0) t = z * (1 - Real.log z) := by
    have h2 := Bench_full hn hG ha1.le
    rw [erLaw_mean_full (a := a) hn hz0 hz1 haz] at h2
    exact (mul_left_cancel₀ hn0.ne' h2).symm
  have hmle : m ≤ z * (1 - Real.log z) := by
    rw [← hmz, hm]
    have := intervalIntegral.integral_mono_on_of_le_Ioo ha1.le i1 i2 fun t ht => hle t ⟨ht.1.le, ht.2⟩
    linarith
  have hzR : z ≤ R := min_le_left _ _
  have hvz : v ≤ z * (lam - 1 - lam * Real.log z) := by
    have := mul_le_mul_of_nonneg_left hmle hlam.le
    rw [hvR]; linarith
  have hzx : z = x := by
    by_contra hne
    exact absurd (phi_lt hlam ha1 hz0 haz hne) (not_lt.2 hvz)
  have hmeq : ∫ t in a..1, tail F t = ∫ t in a..1, tail (erLaw z 0) t := by
    have h2 : lam * (z * (1 - Real.log z)) ≤ lam * m := by
      have : v = z * (lam - 1 - lam * Real.log z) := by rw [hzx]
      linarith
    have h3 := le_antisymm hmle (le_of_mul_le_mul_left h2 hlam)
    rw [← hmz, hm] at h3; linarith
  rw [← hzx]
  refine law_ext_ae hF hG ?_
  rw [intervalIntegral.integral_of_le ha1.le, intervalIntegral.integral_of_le ha1.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hmeq
  exact (integral_eq_iff_of_ae_le ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le).1 i1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le).1 i2)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hle t ⟨ht.1.le, ht.2⟩)).1 hmeq

/-! ### Fixed prices -/

theorem isLaw_one (ha1 : a ≤ 1) : IsLaw a 1 (Measure.dirac (1 : ℝ)) := isLaw_dirac ⟨ha1, le_rfl⟩

theorem tail_dirac (u t : ℝ) : tail (Measure.dirac u) t = if t < u then 1 else 0 := by
  unfold tail; rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
  by_cases h : t < u <;> simp [h]

theorem wtail_dirac (u t : ℝ) : wtail (Measure.dirac u) t = if t ≤ u then 1 else 0 := by
  unfold wtail; rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : t ≤ u <;> simp [h]

theorem Bench_dirac_full (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Icc a 1) : Bench n n (Measure.dirac u) = n * u := by
  have h1 := Bench_mem (n := n) (k := n) (isLaw_dirac (a := u) (b := u) ⟨le_rfl, le_rfl⟩) le_rfl
  exact le_antisymm h1.2 h1.1

section
variable (hn : 1 ≤ n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a < 1)
include hn hlam ha0 ha1

theorem loss_fixed_full (hs : s ∈ Set.Icc a 1) {F : Measure ℝ} (hF : IsLaw a 1 F) :
    loss lam (vick n n ha0 ha1.le le_rfl s hs).toMechanism F =
      ((n * (lam * (a + ∫ t in a..1, tail F t) - s * wtail F s) : ℝ) : EReal) := by
  unfold vick
  rw [loss_lottery ha0 _ le_rfl _ lam hF, lotLoss_fixed, Bench_full hn hF ha1.le, RV_full hn]
  congr 1; ring

theorem mean_le (hs : s ∈ Set.Icc a 1) {F : Measure ℝ} (hF : IsLaw a 1 F) :
    a + ∫ t in a..1, tail F t ≤ (a + ∫ t in a..s, tail F t) + (1 - s) * wtail F s ∧
      ∫ t in a..s, tail F t ≤ s - a := by
  haveI := hF.prob
  have i := fun x y => intervalIntegrable_comp_tail F (g := id) continuous_id x y
  simp only [id] at i
  have h1 := intervalIntegral.integral_add_adjacent_intervals (i a s) (i s 1)
  have h2 : ∫ t in s..1, tail F t ≤ ∫ _t in s..1, wtail F s :=
    intervalIntegral.integral_mono_on hs.2 (i s 1) (by simp) fun t ht =>
      (tail_le_wtail F t).trans (wtail_antitone F ht.1)
  have h3 : ∫ t in a..s, tail F t ≤ ∫ _t in a..s, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hs.1 (i a s) (by simp) fun t _ => tail_le_one F t
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2 h3
  exact ⟨by linarith, h3⟩

theorem loss_dirac_full (hs : s ∈ Set.Icc a 1) {u : ℝ} (hu : u ∈ Set.Icc a 1) :
    loss lam (vick n n ha0 ha1.le le_rfl s hs).toMechanism (Measure.dirac u) =
      ((n * (lam * u - if s ≤ u then s else 0) : ℝ) : EReal) := by
  have hF := isLaw_dirac hu
  have h1 := Bench_dirac_full hn hu
  rw [Bench_full hn hF ha1.le] at h1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [loss_fixed_full hn hlam ha0 ha1 hs hF, mul_left_cancel₀ hn0 h1, wtail_dirac]
  congr 2; split_ifs <;> simp

/-- **A fixed price above the floor.** The supremum of total loss is `n max{λt,λ-t}`, and it is attained
exactly when `λt≤λ-t`. -/
theorem fixed_price_full (hs : s ∈ Set.Ioc a 1) :
    let M := (vick n n ha0 ha1.le le_rfl s ⟨hs.1.le, hs.2⟩).toMechanism
    worstLoss lam M = ((n * max (lam * s) (lam - s) : ℝ) : EReal) ∧
    ((∃ F ∈ Laws a 1, loss lam M F = worstLoss lam M) ↔ lam * s ≤ lam - s) ∧
    loss lam M (Measure.dirac 1) = ((n * (lam - s) : ℝ) : EReal) ∧
    ∀ u ∈ Set.Ico a s, loss lam M (Measure.dirac u) = ((n * (lam * u) : ℝ) : EReal) := by
  intro M
  have hs' : s ∈ Set.Icc a 1 := ⟨hs.1.le, hs.2⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hone : loss lam M (Measure.dirac 1) = ((n * (lam - s) : ℝ) : EReal) := by
    rw [loss_dirac_full hn hlam ha0 ha1 hs' ⟨ha1.le, le_rfl⟩, if_pos hs.2, mul_one]
  have hlow : ∀ u ∈ Set.Ico a s, loss lam M (Measure.dirac u) = ((n * (lam * u) : ℝ) : EReal) := fun u hu => by
    rw [loss_dirac_full hn hlam ha0 ha1 hs' ⟨hu.1, hu.2.le.trans hs.2⟩, if_neg (not_le.2 hu.2), sub_zero]
  have hub : ∀ F ∈ Laws a 1, loss lam M F ≤ ((n * max (lam * s) (lam - s) : ℝ) : EReal) ∧
      (lam - s < lam * s → loss lam M F ≠ ((n * max (lam * s) (lam - s) : ℝ) : EReal)) := by
    intro F hF
    haveI := hF.prob
    obtain ⟨h1, h2⟩ := mean_le hn hlam ha0 ha1 hs' hF
    have hq := wtail_mem F s
    rw [loss_fixed_full hn hlam ha0 ha1 hs' hF]
    have h3 := mul_le_mul_of_nonneg_left h1 hlam.le
    have h4 := mul_le_mul_of_nonneg_left h2 hlam.le
    have m1 := mul_le_mul_of_nonneg_left (le_max_left (lam * s) (lam - s)) (sub_nonneg.2 hq.2)
    have m2 := mul_le_mul_of_nonneg_left (le_max_right (lam * s) (lam - s)) hq.1
    refine ⟨EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left (by linarith) hn0.le), fun hlt he => ?_⟩
    rw [EReal.coe_eq_coe_iff] at he
    have he := mul_left_cancel₀ hn0.ne' he
    rw [max_eq_left hlt.le] at he m1 m2
    have hq0 : wtail F s = 0 := by
      refine le_antisymm (not_lt.1 fun hc => ?_) hq.1
      have := mul_pos hc (sub_pos.2 hlt)
      linarith
    rw [hq0] at h3 he
    have h5 : ∫ t in a..s, tail F t = s - a := by
      refine le_antisymm h2 ?_
      have : lam * (s - a) ≤ lam * ∫ t in a..s, tail F t := by linarith
      exact le_of_mul_le_mul_left this hlam
    have h6 := supp_of_integral_tail hF hs.1.le h5
    have h7 : wtail F s = 1 := by
      unfold wtail
      rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_def, h6]; simp
    linarith
  have hw : worstLoss lam M = ((n * max (lam * s) (lam - s) : ℝ) : EReal) := by
    refine le_antisymm (iSup₂_le fun F hF => (hub F hF).1) ?_
    rcases le_total (lam * s) (lam - s) with h | h
    · rw [max_eq_right h, ← hone]
      exact le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam M F) _ (isLaw_one ha1.le)
    · rw [max_eq_left h]
      refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
      obtain ⟨r, hcr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      refine hcr.le.trans ?_
      rw [EReal.coe_lt_coe_iff] at hr
      have hns : 0 < n * lam := mul_pos hn0 hlam
      obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hs.1 (show r / (n * lam) < s by
        rw [div_lt_iff₀ hns]; linarith))
      have hu : u ∈ Set.Ico a s := ⟨(le_max_left _ _).trans hu1.le, hu2⟩
      refine le_trans ?_ (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam M F) _
        (isLaw_dirac ⟨hu.1, hu2.le.trans hs.2⟩))
      beta_reduce
      rw [hlow u hu, EReal.coe_le_coe_iff]
      have := (le_max_right a (r / (n * lam))).trans hu1.le
      rw [div_le_iff₀ hns] at this; linarith
  refine ⟨hw, ⟨fun ⟨F, hF, he⟩ => ?_, fun h => ⟨_, isLaw_one ha1.le, ?_⟩⟩, hone, hlow⟩
  · by_contra hc
    exact (hub F hF).2 (not_le.1 hc) (he.trans hw)
  · rw [hone, hw, max_eq_right h]

/-- At the floor the no-reserve auction earns `na` at every law, and its worst loss is `n(λ-a)`, at the
point mass at one. -/
theorem floor_price_full :
    let M := (vick n n ha0 ha1.le le_rfl a ⟨le_rfl, ha1.le⟩).toMechanism
    (∀ F ∈ Laws a 1, Rev M F = ((n * a : ℝ) : EReal)) ∧
    worstLoss lam M = ((n * (lam - a) : ℝ) : EReal) ∧
    loss lam M (Measure.dirac 1) = ((n * (lam - a) : ℝ) : EReal) := by
  intro M
  have haI : a ∈ Set.Icc a 1 := ⟨le_rfl, ha1.le⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hone : loss lam M (Measure.dirac 1) = ((n * (lam - a) : ℝ) : EReal) := by
    rw [loss_dirac_full hn hlam ha0 ha1 haI ⟨ha1.le, le_rfl⟩, if_pos ha1.le, mul_one]
  refine ⟨fun F hF => ?_, le_antisymm (iSup₂_le fun F hF => ?_) ?_, hone⟩
  · haveI := hF.prob
    rw [Rev_vick ha0 ha1.le le_rfl _ hF, EReal.coe_eq_coe_iff]
    have := RV_full hn F a
    unfold RV at this; rw [this, wtail_floor hF, mul_one]
  · haveI := hF.prob
    obtain ⟨h1, h2⟩ := mean_le hn hlam ha0 ha1 (s := a) haI hF
    rw [loss_fixed_full hn hlam ha0 ha1 haI hF, EReal.coe_le_coe_iff]
    rw [wtail_floor hF] at h1 ⊢
    simp only [intervalIntegral.integral_same, add_zero, mul_one] at h1 ⊢
    refine mul_le_mul_of_nonneg_left ?_ hn0.le
    nlinarith
  · rw [← hone]
    exact le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam M F) _ (isLaw_one ha1.le)

/-- **The optimal fixed price** is `t=max{a,λ/(1+λ)}`, with value `n(λ-t)`; it is the only one, and the
point mass at one attains the value. -/
theorem det_full :
    let t := max a (lam / (1 + lam))
    value lam (detReserve n n a 1) = ((n * (lam - t) : ℝ) : EReal) ∧
    ∀ (s : ℝ) (hs : s ∈ Set.Icc a 1),
      (IsOptimal lam (detReserve n n a 1) (vick n n ha0 ha1.le le_rfl s hs).toMechanism ↔ s = t) ∧
      (s = t → loss lam (vick n n ha0 ha1.le le_rfl s hs).toMechanism (Measure.dirac 1) =
        ((n * (lam - t) : ℝ) : EReal)) := by
  intro t
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1l : 0 < 1 + lam := by linarith
  have ht1 : t < 1 := max_lt ha1 ((div_lt_one h1l).2 (by linarith))
  have htI : t ∈ Set.Icc a 1 := ⟨le_max_left _ _, ht1.le⟩
  have ht0 : lam - t ≤ lam * t := by
    have := (div_le_iff₀ h1l).1 (le_max_right a (lam / (1 + lam)))
    simp only [t]; linarith
  -- worst losses
  have key : ∀ (s : ℝ) (hs : s ∈ Set.Icc a 1),
      ((n * (lam - t) : ℝ) : EReal) ≤ worstLoss lam (vick n n ha0 ha1.le le_rfl s hs).toMechanism ∧
      (worstLoss lam (vick n n ha0 ha1.le le_rfl s hs).toMechanism = ((n * (lam - t) : ℝ) : EReal) ↔ s = t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      rw [(floor_price_full hn hlam ha0 ha1).2.1, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff,
        mul_right_inj' hn0.ne']
      exact ⟨mul_le_mul_of_nonneg_left (by linarith [htI.1]) hn0.le,
        ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · rw [(fixed_price_full hn hlam ha0 ha1 ⟨h, hs.2⟩).1, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff,
        mul_right_inj' hn0.ne']
      rcases lt_trichotomy s t with h1 | h1 | h1
      · have h2 : lam - t < max (lam * s) (lam - s) := lt_max_of_lt_right (by linarith)
        exact ⟨mul_le_mul_of_nonneg_left h2.le hn0.le, ⟨fun h => absurd h h2.ne', fun h => absurd h h1.ne⟩⟩
      · have h2 : t = lam / (1 + lam) := by
          rcases max_choice a (lam / (1 + lam)) with h3 | h3
          · exact absurd (h1.trans h3) h.ne'
          · exact h3
        have h3 : lam * t = lam - t := by rw [h2]; field_simp; ring
        rw [h1, h3, max_self]; exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
      · have h2 : lam - t < max (lam * s) (lam - s) :=
          lt_max_of_lt_left (ht0.trans_lt (mul_lt_mul_of_pos_left h1 hlam))
        exact ⟨mul_le_mul_of_nonneg_left h2.le hn0.le, ⟨fun h => absurd h h2.ne', fun h => absurd h h1.ne'⟩⟩
  have hv : value lam (detReserve n n a 1) = ((n * (lam - t) : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_iInf₂ fun M hM => ?_)
    · rw [← (key t htI).2.2 rfl]
      exact iInf₂_le _ (mem_detReserve_iff.2 ⟨ha0, ha1.le, le_rfl, t, htI, rfl⟩)
    · obtain ⟨_, _, _, s, hs, rfl⟩ := mem_detReserve_iff.1 hM
      exact (key s hs).1
  refine ⟨hv, fun s hs => ⟨?_, fun h => ?_⟩⟩
  · unfold IsOptimal
    rw [hv, (key s hs).2]
    exact ⟨fun h => h.2, fun h => ⟨mem_detReserve_iff.2 ⟨ha0, ha1.le, le_rfl, s, hs, rfl⟩, h⟩⟩
  · rw [loss_dirac_full hn hlam ha0 ha1 hs ⟨ha1.le, le_rfl⟩, if_pos hs.2, h, mul_one]

end

/-- When every unit must sell and `k=n`, no seller collects more than `na` in total, at any profile. -/
theorem mandatory_full_le (ha1 : a ≤ 1) {M : Mechanism n n a 1} (hM : M ∈ mandatory n n a 1)
    {v : Fin n → ℝ} (hv : v ∈ box n a 1) : ∑ i, M.p v i ≤ n * a := by
  have hx : ∀ w ∈ box n a 1, ∀ i, M.x w i = 1 := fun w hw => by
    have h1 : ∑ i, (1 - M.x w i) = 0 := by rw [Finset.sum_sub_distrib, hM w hw]; simp
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (M.x_le_one w hw i)).1 h1 i (Finset.mem_univ i)
    linarith
  have hp : ∀ i, M.p v i ≤ a := fun i => by
    have ha : a ∈ Set.Icc a 1 := ⟨le_rfl, ha1⟩
    have hw := box_update hv i ha
    have h1 := M.ic v hv i a ha
    have h2 := M.ir _ hw i
    rw [hx _ hw, hx _ hv] at h1
    rw [hx _ hw, Function.update_self] at h2
    linarith
  calc _ ≤ ∑ _i : Fin n, a := Finset.sum_le_sum fun i _ => hp i
    _ = _ := by simp

theorem mandatory_full (ha1 : a ≤ 1) {M : Mechanism n n a 1} (hM : M ∈ mandatory n n a 1)
    {F : Measure ℝ} (hF : IsLaw a 1 F) : Rev M F ≤ ((n * a : ℝ) : EReal) := by
  haveI := hF.prob
  refine (eexp_mono_ae (g := fun _ => (n * a : ℝ)) (hF.ae_box.mono fun v hv => mandatory_full_le ha1 hM hv)).trans ?_
  rw [eexp_of_integrable (integrable_const _)]; simp

/-- Serving everybody at a literal price of zero. -/
def freeMech (n : ℕ) (a : ℝ) (ha0 : 0 ≤ a) : Mechanism n n a 1 where
  x _ _ := 1
  p _ _ := 0
  meas_x _ := measurable_const
  meas_p _ := measurable_const
  x_nonneg _ _ _ := zero_le_one
  x_le_one _ _ _ := le_rfl
  feasible _ _ := by simp
  ic _ _ _ _ _ := le_rfl
  ir _ hv i := by simpa using ha0.trans (hv i).1

/-- **A literal price of zero** gives worst loss `nλ` and ratio zero. -/
theorem free_full (hn : 1 ≤ n) (hlam : 0 < lam) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    worstLoss lam (freeMech n a ha0) = ((n * lam : ℝ) : EReal) ∧ worstRatio (freeMech n a ha0) = 0 := by
  have hR : ∀ F : Measure ℝ, Rev (freeMech n a ha0) F = 0 := fun F => by
    unfold Rev eexp freeMech; simp
  have hF1 := isLaw_one ha1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hBench := Bench_dirac_full hn (a := a) (u := 1) ⟨ha1, le_rfl⟩
  refine ⟨le_antisymm (iSup₂_le fun F hF => ?_) ?_, le_antisymm ?_ (le_iInf₂ fun F _ => ?_)⟩
  · unfold loss; rw [hR, sub_zero, EReal.coe_le_coe_iff]
    have := mul_le_mul_of_nonneg_left (Bench_mem (n := n) (k := n) hF le_rfl).2 hlam.le
    linarith
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun F (_ : F ∈ Laws a 1) => loss lam _ F) _ hF1)
    unfold loss; rw [hR, sub_zero, hBench]; congr 1; ring
  · refine (iInf₂_le (f := fun F _ => Rev (freeMech n a ha0) F / ((Bench n n F : ℝ) : EReal)) _
      ⟨hF1, by rw [hBench]; linarith⟩).trans ?_
    beta_reduce
    rw [hR]; simp
  · rw [hR]; simp

/-! ### Ratios for `k=n` -/

theorem ratios_full (hn : 1 ≤ n) (ha0 : 0 < a) (ha1 : a < 1) :
    ratio (univ : Set (Mechanism n n a 1)) = ((1 / (1 - Real.log a) : ℝ) : EReal) ∧
    ratio (standard n n a 1) = ((1 / (1 - Real.log a) : ℝ) : EReal) ∧
    ratio (randReserve n n a 1) = ((1 / (1 - Real.log a) : ℝ) : EReal) ∧
    ratio (detReserve n n a 1) = ((a : ℝ) : EReal) ∧ ratio (noReserve n n a 1) = ((a : ℝ) : EReal) := by
  have hl := Real.log_neg ha0 ha1
  have h1 : 0 < 1 - Real.log a := by linarith
  have hα : 0 < 1 / (1 - Real.log a) := one_div_pos.2 h1
  have hx : xFull (1 / (1 - Real.log a)) a = a := by
    refine max_eq_left ?_
    rw [← Real.le_log_iff_exp_le ha0]; simp
  have hV : Vfull n (1 / (1 - Real.log a)) a = 0 := by
    unfold Vfull; rw [hx]; field_simp; ring
  have hs := (full_supply hn hα ha0.le ha1).2.2.2.2.2.2.2
  rw [hV] at hs
  refine ⟨ratio_eq_of_zero ha0 hn le_rfl _ hs.1, ratio_eq_of_zero ha0 hn le_rfl _ hs.2.1,
    ratio_eq_of_zero ha0 hn le_rfl _ hs.2.2.1, ratio_eq_of_zero ha0 hn le_rfl _ ?_,
    ratio_eq_of_zero ha0 hn le_rfl _ ?_⟩
  · have h2 := (det_full hn ha0 ha0.le ha1).1
    rw [h2, max_eq_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)), sub_self, mul_zero]; rfl
  · refine le_antisymm ?_ (le_iInf₂ fun M hM => ?_)
    · refine (iInf₂_le _ (mem_noReserve_iff.2 ⟨ha0.le, ha1.le, le_rfl, rfl⟩)).trans ?_
      rw [(floor_price_full hn ha0 ha0.le ha1).2.1, sub_self, mul_zero]; rfl
    · obtain ⟨_, _, _, rfl⟩ := mem_noReserve_iff.1 hM
      rw [(floor_price_full hn ha0 ha0.le ha1).2.1, sub_self, mul_zero]; rfl

end RMUA
