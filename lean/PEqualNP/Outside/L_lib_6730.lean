import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6730 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((813427088 : Nat) + (1742745966 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((813427088 : Nat) + (1742745966 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((813427088 : Nat) + (1742745966 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
        ∀ i, P j i = P k i → Q j k i = P j i) →
      n ≤ cover.card := by
    intro n P Q hP hQ
    have hin : ∀ j, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if P j i then 1 else 0) :=
      fun j => (h (P j)).1 (hP j)
    choose f hf hfx using hin
    have hinj : Function.Injective f := by
      intro j k hjk
      by_contra hne
      obtain ⟨hQf, hQa⟩ := hQ j k hne
      have hT : Nat.testBit ((813427088 : Nat) + (1742745966 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
        refine (h (Q j k)).2 ⟨f j, hf j, fun i => ?_⟩
        have e1 := hfx j i
        have e2 := hfx k i
        rw [← hjk] at e2
        by_cases hpq : P j i = P k i
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · right
            rw [hQa i hpq]
            exact e1
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · rcases e2 with e2 | e2
            · exact Or.inl e2
            · exfalso
              rw [e1] at e2
              revert hpq e2
              generalize P j i = a
              generalize P k i = b
              cases a <;> cases b <;> decide
      rw [hQf] at hT
      exact Bool.false_ne_true hT
    have hg : Function.Injective (fun j => (⟨f j, hf j⟩ : cover)) :=
      fun j k e => hinj (congrArg Subtype.val e)
    have hle := Fintype.card_le_of_injective _ hg
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  have hn := key 17 (fun j i => Nat.testBit (([4, 7, 11, 14, 8, 19, 16, 22, 38, 35, 44, 55, 37, 13, 28, 57, 58] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 6, 12, 12, 12, 23, 0, 6, 36, 39, 36, 52, 36, 12, 12, 60, 60, 6, 0, 3, 6, 12, 23, 23, 23, 39, 39, 47, 39, 39, 5, 31, 63, 63, 12, 3, 0, 10, 10, 27, 27, 31, 47, 43, 47, 63, 47, 9, 31, 59, 59, 12, 6, 10, 0, 12, 31, 30, 30, 46, 47, 46, 63, 47, 12, 30, 63, 46, 12, 12, 10, 12, 0, 27, 24, 30, 46, 43, 12, 63, 41, 12, 24, 41, 42, 23, 23, 27, 31, 27, 0, 18, 23, 51, 51, 63, 51, 51, 31, 31, 59, 59, 0, 23, 27, 30, 24, 18, 0, 18, 52, 51, 60, 52, 52, 25, 24, 49, 50, 6, 23, 31, 30, 30, 23, 18, 0, 6, 51, 60, 23, 52, 31, 30, 63, 50, 36, 39, 47, 46, 46, 51, 52, 6, 0, 39, 46, 39, 39, 47, 60, 63, 50, 39, 39, 43, 47, 43, 51, 51, 51, 39, 0, 47, 51, 39, 47, 63, 59, 59, 36, 47, 47, 46, 12, 63, 60, 60, 46, 47, 0, 63, 36, 12, 60, 60, 60, 52, 39, 63, 63, 63, 51, 52, 23, 39, 51, 63, 0, 39, 63, 63, 63, 63, 36, 39, 47, 47, 41, 51, 52, 52, 39, 39, 36, 39, 0, 5, 60, 49, 63, 12, 5, 9, 12, 12, 31, 25, 31, 47, 47, 12, 63, 5, 0, 12, 41, 63, 12, 31, 31, 30, 24, 31, 24, 30, 60, 63, 60, 63, 60, 12, 0, 60, 60, 60, 63, 59, 63, 41, 59, 49, 63, 63, 59, 60, 63, 49, 41, 60, 0, 59, 60, 63, 59, 46, 42, 59, 50, 50, 50, 59, 60, 63, 63, 63, 60, 59, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
