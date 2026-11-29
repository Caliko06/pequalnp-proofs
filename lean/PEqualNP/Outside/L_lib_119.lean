import Mathlib

namespace PEqualNP.Outside.L_lib_119

lemma sum_pow_two (m : ℕ) : ∑ l : Fin m, (2 : ℕ) ^ (l : ℕ) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [pow_succ]
    omega

lemma card_vector_bool (k : ℕ) : Fintype.card (List.Vector Bool k) = 2 ^ k := by
  simp

end PEqualNP.Outside.L_lib_119

theorem PEqualNP.Outside.L_lib_119 : (∀ n : ℕ, 1 ≤ n → ∀ g : (Σ l : Fin (n - 1), List.Vector Bool l) → List.Vector Bool n, 2 ^ (n - 1) + 1 ≤ (Finset.univ.filter (fun y : List.Vector Bool n => ∀ x, g x ≠ y)).card) := by
  intro n hn g
  have hsub : (Finset.univ : Finset (List.Vector Bool n)) ⊆
      Finset.univ.filter (fun y : List.Vector Bool n => ∀ x, g x ≠ y) ∪
      Finset.univ.image g := by
    intro y _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    by_cases h : ∀ x, g x ≠ y
    · exact Or.inl ⟨Finset.mem_univ y, h⟩
    · push Not at h
      rcases h with ⟨x, hx⟩
      exact Or.inr ⟨x, Finset.mem_univ x, hx⟩
  have hcard_le : Fintype.card (List.Vector Bool n) ≤
      (Finset.univ.filter (fun y : List.Vector Bool n => ∀ x, g x ≠ y)).card +
      (Finset.univ.image g).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (Finset.univ.filter (fun y : List.Vector Bool n => ∀ x, g x ≠ y))
      (Finset.univ.image g)
    rw [Finset.card_univ] at h1
    exact h1.trans h2
  have himg : (Finset.univ.image g).card ≤ 2 ^ (n - 1) - 1 := by
    calc (Finset.univ.image g).card
      _ ≤ (Finset.univ : Finset (Σ l : Fin (n - 1), List.Vector Bool l)).card :=
          Finset.card_image_le
      _ = Fintype.card (Σ l : Fin (n - 1), List.Vector Bool l) := Finset.card_univ
      _ = ∑ l : Fin (n - 1), Fintype.card (List.Vector Bool l.1) := Fintype.card_sigma
      _ = ∑ l : Fin (n - 1), (2 : ℕ) ^ (l : ℕ) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          exact PEqualNP.Outside.L_lib_119.card_vector_bool l.1
      _ = 2 ^ (n - 1) - 1 := PEqualNP.Outside.L_lib_119.sum_pow_two (n - 1)
  have hdom : Fintype.card (List.Vector Bool n) = 2 ^ n :=
    PEqualNP.Outside.L_lib_119.card_vector_bool n
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hne : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hne, pow_succ']
  have hpow_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  omega
