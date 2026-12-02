import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6978 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3450101283 : Nat) + (1373349693 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3450101283 : Nat) + (1373349693 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3450101283 : Nat) + (1373349693 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3450101283 : Nat) + (1373349693 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([12, 18, 24, 47, 0, 5, 9, 35, 49, 36, 40, 10, 31, 55, 60] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 28, 28, 46, 8, 13, 13, 46, 61, 44, 44, 8, 29, 63, 44, 28, 0, 16, 63, 16, 22, 25, 50, 50, 50, 58, 2, 22, 50, 58, 28, 16, 0, 63, 16, 29, 25, 59, 57, 44, 8, 8, 29, 63, 28, 46, 63, 63, 0, 46, 39, 43, 43, 63, 46, 46, 46, 63, 63, 63, 8, 16, 16, 46, 0, 4, 8, 33, 33, 4, 8, 8, 29, 53, 44, 13, 22, 29, 39, 4, 0, 13, 39, 53, 4, 44, 15, 29, 53, 61, 13, 25, 25, 43, 8, 13, 0, 43, 57, 44, 8, 8, 29, 63, 61, 46, 50, 59, 43, 33, 39, 43, 0, 33, 39, 43, 43, 63, 39, 63, 61, 50, 57, 63, 33, 53, 57, 33, 0, 53, 57, 59, 63, 53, 61, 44, 50, 44, 46, 4, 4, 44, 39, 53, 0, 44, 46, 63, 53, 44, 44, 58, 8, 46, 8, 44, 8, 43, 57, 44, 0, 8, 63, 63, 44, 8, 2, 8, 46, 8, 15, 8, 43, 59, 46, 8, 0, 15, 63, 58, 29, 22, 29, 63, 29, 29, 29, 63, 63, 63, 63, 15, 0, 63, 63, 63, 50, 63, 63, 53, 53, 63, 39, 53, 53, 63, 63, 63, 0, 63, 44, 58, 28, 63, 44, 61, 61, 63, 61, 44, 44, 58, 63, 63, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
