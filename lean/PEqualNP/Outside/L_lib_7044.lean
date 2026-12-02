import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7044 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3346533865 : Nat) + (207204938 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3346533865 : Nat) + (207204938 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3346533865 : Nat) + (207204938 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3346533865 : Nat) + (207204938 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([0, 25, 31, 44, 47, 41, 48, 5, 26, 11, 59, 35, 20, 38] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 17, 29, 40, 46, 40, 32, 4, 18, 9, 57, 34, 16, 36, 17, 0, 29, 61, 63, 57, 57, 29, 27, 27, 57, 57, 29, 63, 29, 29, 0, 63, 63, 63, 63, 29, 27, 27, 63, 63, 29, 63, 40, 61, 63, 0, 46, 40, 60, 37, 62, 46, 63, 46, 60, 46, 46, 63, 63, 46, 0, 43, 63, 39, 63, 43, 63, 43, 63, 46, 40, 57, 63, 40, 43, 0, 57, 37, 57, 43, 57, 43, 61, 46, 32, 57, 63, 60, 63, 57, 0, 53, 56, 57, 57, 50, 16, 50, 4, 29, 29, 37, 39, 37, 53, 0, 29, 15, 63, 39, 4, 39, 18, 27, 27, 62, 63, 57, 56, 29, 0, 27, 27, 50, 28, 62, 9, 27, 27, 46, 43, 43, 57, 15, 27, 0, 43, 43, 29, 46, 57, 57, 63, 63, 63, 57, 57, 63, 27, 43, 0, 43, 63, 63, 34, 57, 63, 46, 43, 43, 50, 39, 50, 43, 43, 0, 55, 39, 16, 29, 29, 60, 63, 61, 16, 4, 28, 29, 63, 55, 0, 36, 36, 63, 63, 46, 46, 46, 50, 39, 62, 46, 63, 39, 36, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
