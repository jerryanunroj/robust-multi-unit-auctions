import RobustMultiUnitAuctions.Theorem3

/-!
# Comparative statics of the random reserve, and the single-unit formulas

As `a` increases from `a̲` to `a₀`, the parameter `p` of Theorem 4 falls continuously from `1` to `π₀`,
nature's floor mass `1-p` rises, and the seller's floor mass `β=λ/h(p)` rises from zero to one.
-/

set_option linter.unusedSectionVars false

namespace RMUA
open Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {a b lam p q t s : ℝ}

section
variable (hk : 1 ≤ k) (hkn : k < n) (hlam : 0 < lam)
include hk hkn hlam

theorem pR_aZero : pR n k lam (aZero n k lam) = pZero n k lam :=
  pR_high hk hkn hlam (aZero_order hk hkn hlam).2.2.2 le_rfl

theorem pR_strictAnti : StrictAntiOn (pR n k lam) (Set.Icc (aLow n k lam) (aZero n k lam)) := by
  intro a ha a' ha' hlt
  have hp0 := pZero_spec hk hkn hlam
  have hr := aLow_spec hk hkn hlam
  rcases eq_or_lt_of_le ha.1 with h1 | h1
  · rw [← h1, pR_low le_rfl]
    rcases eq_or_lt_of_le ha'.2 with h2 | h2
    · rw [h2, pR_aZero hk hkn hlam]; exact hp0.1.2
    · exact (pR_mid hk hkn hlam ⟨h1.trans_lt hlt, h2⟩).1.2
  have hm := pR_mid hk hkn hlam ⟨h1, hlt.trans_le ha'.2⟩
  rcases eq_or_lt_of_le ha'.2 with h2 | h2
  · rw [h2, pR_aZero hk hkn hlam]; exact hm.1.1
  have hm' := pR_mid hk hkn hlam ⟨h1.trans hlt, h2⟩
  by_contra hcon
  push Not at hcon
  have ha0 : 0 < a := hr.1.1.trans h1
  have ha1 : a' < 1 := h2.trans (aZero_order hk hkn hlam).2.2.2
  have hpp := hp0.1.1.trans hm.1.1
  have hg := gg_pos (n := n) hk hkn hpp hm.1.2.le
  have e1 : Hcap n k (a' * gg n k (pR n k lam a)) (pR n k lam a) <
      Hcap n k (a * gg n k (pR n k lam a)) (pR n k lam a) :=
    Hcap_strictAnti_left hk hkn (mul_pos ha0 hg) (mul_lt_mul_of_pos_right hlt hg)
      (mid_root_lt hk hkn hlam hm.1 hm.2) hm.1.2.le
  have e2 : Hcap n k (a' * gg n k (pR n k lam a')) (pR n k lam a') ≤
      Hcap n k (a' * gg n k (pR n k lam a)) (pR n k lam a) := by
    rcases eq_or_lt_of_le hcon with h3 | h3
    · rw [← h3]
    · exact (mid_strictAnti hk hkn (ha0.trans hlt) ha1 hpp h3 hm'.1.2.le).le
  have := mul_lt_mul_of_pos_left (e2.trans_lt e1) hlam
  rw [hm.2, hm'.2] at this
  exact lt_irrefl _ this

theorem pR_surj : pR n k lam '' Set.Icc (aLow n k lam) (aZero n k lam) = Set.Icc (pZero n k lam) 1 := by
  have hp0 := pZero_spec hk hkn hlam
  have hr := aLow_spec hk hkn hlam
  have ho := aZero_order (n := n) hk hkn hlam
  have hrd : aLow n k lam < aZero n k lam := (ho.1.trans ho.2.1).trans ho.2.2.1
  ext p
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hanti := (pR_strictAnti hk hkn hlam).antitoneOn
    have h1 := hanti ha ⟨hrd.le, le_rfl⟩ ha.2
    have h2 := hanti ⟨le_rfl, hrd.le⟩ ha ha.1
    rw [pR_aZero hk hkn hlam] at h1; rw [pR_low le_rfl] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with h3 | h3
    · exact ⟨_, ⟨hrd.le, le_rfl⟩, by rw [pR_aZero hk hkn hlam, h3]⟩
    rcases eq_or_lt_of_le h2 with h4 | h4
    · exact ⟨_, ⟨le_rfl, hrd.le⟩, by rw [pR_low le_rfl, h4]⟩
    have hpp := hp0.1.1.trans h3
    have hg := gg_pos (n := n) hk hkn hpp h4.le
    set φ : ℝ → ℝ := fun a => lam * Hcap n k (a * gg n k p) p
    have hc : ContinuousOn φ (Set.Icc (aLow n k lam) (aZero n k lam)) := by
      have e : φ = fun a => lam * (Ncap n k (min (a * gg n k p) p) p / D n k (min (a * gg n k p) p)) := by
        funext a; simp only [φ]; rw [Hcap_eq_min hk hpp.le h4]
      rw [e]
      have hmem : ∀ a ∈ Set.Icc (aLow n k lam) (aZero n k lam), 0 < min (a * gg n k p) p ∧
          min (a * gg n k p) p < 1 := fun a ha =>
        ⟨lt_min (mul_pos (hr.1.1.trans_le ha.1) hg) hpp, (min_le_right _ _).trans_lt h4⟩
      have hmc : ContinuousOn (fun a => min (a * gg n k p) p) (Set.Icc (aLow n k lam) (aZero n k lam)) :=
        (by fun_prop : Continuous fun a => min (a * gg n k p) p).continuousOn
      refine (ContinuousOn.div ?_ (continuous_D.comp_continuousOn hmc)
        fun a ha => (D_pos hk (hmem a ha).1.le (hmem a ha).2).ne').const_mul lam |>.congr fun _ _ => rfl
      exact ((continuousOn_I.comp hmc fun a ha => (hmem a ha).1).sub continuousOn_const).add continuousOn_const
    have hlow : 1 < φ (aLow n k lam) := by
      have h5 := mid_strictAnti hk hkn hr.1.1 hr.1.2 hpp h4 le_rfl
      rw [gg_one hkn, mul_one, Hcap_one hkn hr.1.2] at h5
      have := mul_lt_mul_of_pos_left h5 hlam
      rwa [hr.2] at this
    have hhigh : φ (aZero n k lam) < 1 := no_root_high hk hkn hlam ho.2.2.2 le_rfl ⟨h3, h4⟩
    obtain ⟨a, ha, he⟩ := intermediate_value_Ioo' hrd.le hc ⟨hhigh, hlow⟩
    refine ⟨a, ⟨ha.1.le, ha.2.le⟩, ?_⟩
    exact (mid_root hk hkn hlam ha).unique (pR_mid hk hkn hlam ha) ⟨⟨h3, h4⟩, he⟩

theorem pR_continuousOn : ContinuousOn (pR n k lam) (Set.Icc (aLow n k lam) (aZero n k lam)) := by
  set S := Set.Icc (aLow n k lam) (aZero n k lam)
  set f : ℝ → ℝ := fun a => -pR n k lam a
  have hf : StrictMonoOn f S := fun x hx y hy hxy => neg_lt_neg (pR_strictAnti hk hkn hlam hx hy hxy)
  have him : f '' S = Set.Icc (-1) (-pZero n k lam) := by
    have : f '' S = Neg.neg '' (pR n k lam '' S) := by rw [Set.image_image]
    rw [this, pR_surj hk hkn hlam]; simp
  haveI : Set.OrdConnected (f '' S) := by rw [him]; exact Set.ordConnected_Icc
  have h1 := (hf.orderIso f S).continuous
  have h2 : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_subtype_val.comp h1
  have := h2.neg
  simpa [f] using this

/-- **Comparative statics of the common random reserve** (end of Section 5.2). -/
theorem random_reserve_statics :
    pR n k lam (aLow n k lam) = 1 ∧ pR n k lam (aZero n k lam) = pZero n k lam ∧
    StrictAntiOn (pR n k lam) (Set.Icc (aLow n k lam) (aZero n k lam)) ∧
    ContinuousOn (pR n k lam) (Set.Icc (aLow n k lam) (aZero n k lam)) ∧
    lam / h n k (pR n k lam (aLow n k lam)) = 0 ∧ lam / h n k (pR n k lam (aZero n k lam)) = 1 ∧
    StrictMonoOn (fun a => lam / h n k (pR n k lam a)) (Set.Icc (aLow n k lam) (aZero n k lam)) ∧
    ContinuousOn (fun a => lam / h n k (pR n k lam a)) (Set.Icc (aLow n k lam) (aZero n k lam)) := by
  have hp0 := pZero_spec hk hkn hlam
  have hanti := pR_strictAnti hk hkn hlam
  have hcont := pR_continuousOn hk hkn hlam
  have h1' : h n k 1 = 0 := by unfold h; rw [D_one hkn]; simp
  have hmem : ∀ a ∈ Set.Icc (aLow n k lam) (aZero n k lam), pR n k lam a ∈ Set.Icc (pZero n k lam) 1 :=
    fun a ha => pR_surj hk hkn hlam ▸ Set.mem_image_of_mem _ ha
  have hanti2 : StrictAntiOn (fun p => lam / h n k p) (Set.Icc (pZero n k lam) 1) := by
    intro x hx y hy hxy
    have hx1 : x < 1 := hxy.trans_le hy.2
    have hhx := h_pos hk hkn (hp0.1.1.trans_le hx.1) hx1
    rcases eq_or_lt_of_le hy.2 with h2 | h2
    · beta_reduce; rw [h2, h1', div_zero]; exact div_pos hlam hhx
    · exact div_lt_div_of_pos_left hlam hhx
        (h_strictMonoOn hk hkn ⟨hp0.1.1.le.trans hx.1, hx1⟩ ⟨hp0.1.1.le.trans hy.1, h2⟩ hxy)
  have hc2 : ContinuousOn (fun p => lam / h n k p) (Set.Icc (pZero n k lam) 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with h2 | h2
    · rw [h2]
      have h3 := (tendsto_inv_h hk hkn).const_mul lam
      rw [mul_zero] at h3
      have h4 : ContinuousWithinAt (fun p => lam / h n k p) (Set.Iio 1) 1 := by
        unfold ContinuousWithinAt; beta_reduce; rw [h1', div_zero]
        exact h3.congr fun q => by ring
      have h5 := continuousWithinAt_insert_self.2 h4
      exact h5.mono fun z hz => by
        rcases eq_or_lt_of_le hz.2 with h6 | h6
        · exact Or.inl h6
        · exact Or.inr h6
    · have hx0 := hp0.1.1.trans_le hx.1
      have h3 := (continuousOn_h (n := n) hk).continuousAt (Ico_mem_nhds hx0 h2)
      exact (continuousAt_const.div h3 (h_pos hk hkn hx0 h2).ne').continuousWithinAt
  refine ⟨pR_low le_rfl, pR_aZero hk hkn hlam, hanti, hcont, ?_, ?_, ?_, hc2.comp hcont hmem⟩
  · rw [pR_low le_rfl, h1', div_zero]
  · rw [pR_aZero hk hkn hlam, hp0.2, div_self hlam.ne']
  · exact fun x hx y hy hxy => hanti2 (hmem y hy) (hmem x hx) (hanti hx hy hxy)

end

/-! ### One unit -/

section one
variable (hn : 2 ≤ n)
include hn

theorem D_k1 (q : ℝ) : D n 1 q = (1 - q) ^ (n - 1) := by
  rw [D_eq_sum (by omega) le_rfl]; simp [binP]

theorem h_k1 (hq : q < 1) : h n 1 q = (n - 1) * q / (1 - q) := by
  have h1 : 1 - q ≠ 0 := (sub_pos.2 hq).ne'
  unfold h; rw [D_k1 hn]; unfold binP
  have e : (1 - q) ^ (n - 1) = (1 - q) ^ (n - 1 - 1) * (1 - q) := by rw [← pow_succ]; congr 1; omega
  have e2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [(by omega : 1 ≤ n)]; ring
  rw [e]; simp only [Nat.choose_one_right, pow_one, Nat.cast_one, one_mul, e2]
  field_simp

theorem L_k1 (q : ℝ) : L n 1 q = (1 - q) ^ n / n := by
  unfold L
  simp_rw [D_k1 hn]
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (n - 1)) 1]
  simp only [sub_self]
  rw [integral_pow]
  have : n - 1 + 1 = n := by omega
  rw [this, zero_pow (by omega), sub_zero]
  push_cast [(by omega : 1 ≤ n)]; ring

theorem zeta_k1 (hq : q < 1) : zeta n 1 q = n * q / (1 - q) := by
  have h1 : 1 - q ≠ 0 := (sub_pos.2 hq).ne'
  have h2 : (n : ℝ) ≠ 0 := by positivity
  unfold zeta; rw [D_k1 hn, L_k1 hn]
  have e : (1 - q) ^ n = (1 - q) ^ (n - 1) * (1 - q) := by rw [← pow_succ]; congr 1; omega
  rw [e]; field_simp

variable (hlam : 0 < lam)
include hlam

theorem pZero_k1 : pZero n 1 lam = lam / (n - 1 + lam) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n - 1 + lam := by linarith
  have h2 : lam / (n - 1 + lam) < 1 := (div_lt_one h0).2 (by linarith)
  refine (existsUnique_pZero le_rfl (by omega) hlam).unique (pZero_spec le_rfl (by omega) hlam)
    ⟨⟨div_pos hlam h0, h2⟩, ?_⟩
  rw [h_k1 hn h2]
  have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
  have e : 1 - lam / (n - 1 + lam) = (n - 1) / (n - 1 + lam) := by
    rw [eq_div_iff h0.ne', sub_mul, div_mul_cancel₀ _ h0.ne']; ring
  rw [e]; field_simp

theorem qf_k1 : qf n 1 lam = lam / (n + lam) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n + lam := by linarith
  have h2 : lam / (n + lam) < 1 := (div_lt_one h0).2 (by linarith)
  refine (existsUnique_qf le_rfl (by omega) hlam).unique (qf_spec le_rfl (by omega) hlam) ⟨⟨div_pos hlam h0, ?_⟩, ?_⟩
  · rw [pZero_k1 hn hlam]; exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)
  · rw [zeta_k1 hn h2]
    have h3 : (n : ℝ) ≠ 0 := by linarith
    have e : 1 - lam / (n + lam) = n / (n + lam) := by
      rw [eq_div_iff h0.ne', sub_mul, div_mul_cancel₀ _ h0.ne']; ring
    rw [e]; field_simp

/-- `t_f=λ/(n+λ)` for one unit. -/
theorem tf_k1 : tf n 1 lam = lam / (n + lam) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n + lam := by linarith
  have h2 : lam / (n + lam) < 1 := (div_lt_one h0).2 (by linarith)
  unfold tf; rw [qf_k1 hn hlam, h_k1 hn h2]
  have h3 : (n : ℝ) ≠ 0 := by linarith
  have e : (n - 1) * (lam / (n + lam)) / (1 - lam / (n + lam)) = (n - 1) * lam / n := by
    have e : 1 - lam / (n + lam) = n / (n + lam) := by
      rw [eq_div_iff h0.ne', sub_mul, div_mul_cancel₀ _ h0.ne']; ring
    rw [e]; field_simp
  have e2 : lam - (n - 1) * lam / n = lam / n := by field_simp; ring
  have e3 : 1 + lam - (n - 1) * lam / n = (n + lam) / n := by field_simp; ring
  rw [e, e2, e3]; field_simp

/-- `a₀=nλ/((1+λ)n-1)` for one unit. -/
theorem aZero_k1 : aZero n 1 lam = n * lam / ((1 + lam) * n - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := (pZero_spec (n := n) le_rfl (by omega) hlam).1
  have h1 : 1 - pZero n 1 lam ≠ 0 := (sub_pos.2 hp.2).ne'
  have h3 : (n : ℝ) ≠ 0 := by linarith
  have h4 : (0 : ℝ) < (1 + lam) * n - 1 := by nlinarith
  have h0 : (0 : ℝ) < n - 1 + lam := by linarith
  have e : gg n 1 (pZero n 1 lam) = pZero n 1 lam + (1 - pZero n 1 lam) / n := by
    unfold gg; rw [D_k1 hn, L_k1 hn]
    have e : (1 - pZero n 1 lam) ^ n = (1 - pZero n 1 lam) ^ (n - 1) * (1 - pZero n 1 lam) := by
      rw [← pow_succ]; congr 1; omega
    rw [e]; field_simp
  unfold aZero; rw [e, pZero_k1 hn hlam]
  have h5 : lam / (n - 1 + lam) + (1 - lam / (n - 1 + lam)) / n = ((1 + lam) * n - 1) / ((n - 1 + lam) * n) := by
    field_simp; ring
  rw [h5]; field_simp

end one

end RMUA
