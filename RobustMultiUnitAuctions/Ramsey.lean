import Mathlib

/-!
# Ramsey's theorem for finite subsets of an infinite set

The selection argument in the proof of Lemma 4: color the `m`-subsets of an infinite set of natural
numbers with finitely many colors; some infinite subset has all its `m`-subsets of one color.
-/

namespace RMUA
open Finset

/-- **Ramsey's theorem** for `m`-subsets of an infinite set of naturals. -/
theorem ramsey {κ : Type*} [Finite κ] (m : ℕ) : ∀ (c : Finset ℕ → κ) {A : Set ℕ}, A.Infinite →
    ∃ B ⊆ A, B.Infinite ∧ ∃ x : κ, ∀ S : Finset ℕ, ↑S ⊆ B → #S = m → c S = x := by
  induction m with
  | zero =>
    intro c A hA
    exact ⟨A, subset_rfl, hA, c ∅, fun S _ hS => by rw [Finset.card_eq_zero.1 hS]⟩
  | succ m ih =>
    intro c A hA
    -- one step: a point `x`, and an infinite set beyond it whose `m`-subsets get one color with `x`
    have step : ∀ X : {X : Set ℕ // X.Infinite}, ∃ x ∈ X.1, ∃ Y : {Y : Set ℕ // Y.Infinite}, ∃ u : κ,
        Y.1 ⊆ X.1 ∧ (∀ y ∈ Y.1, x < y) ∧ ∀ S : Finset ℕ, ↑S ⊆ Y.1 → #S = m → c (insert x S) = u := by
      rintro ⟨X, hX⟩
      obtain ⟨x, hx⟩ := hX.nonempty
      have hX' : (X \ Set.Iic x).Infinite := hX.diff (Set.finite_Iic x)
      obtain ⟨Y, hY, hYi, u, hu⟩ := ih (fun S => c (insert x S)) hX'
      exact ⟨x, hx, ⟨Y, hYi⟩, u, fun y hy => (hY hy).1, fun y hy => not_le.1 (hY hy).2, hu⟩
    choose f hf g u h1 h2 h3 using step
    let X : ℕ → {X : Set ℕ // X.Infinite} := fun i => Nat.rec ⟨A, hA⟩ (fun _ X => g X) i
    have hXs : ∀ i, X (i + 1) = g (X i) := fun i => rfl
    have hanti : ∀ i j, i ≤ j → (X j).1 ⊆ (X i).1 := by
      intro i j hij
      induction hij with
      | refl => exact subset_rfl
      | step _ ihj => exact (h1 _).trans ihj
    let x : ℕ → ℕ := fun i => f (X i)
    have hlt : ∀ i j, i < j → x i < x j := fun i j hij => by
      refine h2 (X i) _ ?_
      rw [← hXs]; exact hanti (i + 1) j hij (hf (X j))
    have hmono : StrictMono x := fun i j hij => hlt i j hij
    obtain ⟨w, hw⟩ := Finite.exists_infinite_fiber fun i => u (X i)
    rw [Set.infinite_coe_iff] at hw
    refine ⟨x '' ((fun i => u (X i)) ⁻¹' {w}), ?_, hw.image hmono.injective.injOn, w, ?_⟩
    · rintro _ ⟨i, -, rfl⟩; exact hanti 0 i (Nat.zero_le _) (hf (X i))
    · intro S hS hc
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨i, hi, hie⟩ := hS (S.min'_mem hne)
      have hi' : u (X i) = w := hi
      have hmem : x i ∈ S := by rw [hie]; exact S.min'_mem hne
      rw [← Finset.insert_erase hmem, ← hi']
      refine h3 (X i) _ (fun y hy => ?_) (by rw [Finset.card_erase_of_mem hmem, hc]; rfl)
      obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 hy
      obtain ⟨j, -, rfl⟩ := hS hy2
      have h4 : x i < x j := lt_of_le_of_ne (hie ▸ S.min'_le _ hy2) (Ne.symm hy1)
      have h5 : i < j := hmono.lt_iff_lt.1 h4
      rw [← hXs]; exact hanti (i + 1) j h5 (hf (X j))

/-- The selection applied successively to all sizes `m < M`. -/
theorem ramsey_all {κ : Type*} [Finite κ] (c : Finset ℕ → κ) (M : ℕ) :
    ∃ B : Set ℕ, B.Infinite ∧ ∀ m < M, ∃ x : κ, ∀ S : Finset ℕ, ↑S ⊆ B → #S = m → c S = x := by
  induction M with
  | zero => exact ⟨Set.univ, Set.infinite_univ, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ M ih =>
    obtain ⟨B, hB, h⟩ := ih
    obtain ⟨B', hB', hi, x, hx⟩ := ramsey M c hB
    refine ⟨B', hi, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | rfl
    · obtain ⟨y, hy⟩ := h m h1
      exact ⟨y, fun S hS => hy S (hS.trans hB')⟩
    · exact ⟨x, hx⟩

end RMUA
