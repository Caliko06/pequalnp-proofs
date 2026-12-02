import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6674 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1929643591 : Nat) + (4040779199 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1929643591 : Nat) + (4040779199 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1929643591 : Nat) + (4040779199 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1929643591 : Nat) + (4040779199 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([6, 18, 9, 10, 40, 0, 46, 48, 37, 51, 54, 30, 24, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 22, 15, 14, 44, 4, 38, 50, 38, 50, 38, 22, 26, 53, 22, 0, 27, 26, 58, 16, 58, 50, 53, 50, 50, 26, 26, 59, 15, 27, 0, 11, 41, 8, 47, 57, 41, 59, 59, 31, 8, 57, 14, 26, 11, 0, 8, 8, 14, 58, 47, 59, 58, 26, 26, 59, 44, 58, 41, 8, 0, 8, 44, 56, 44, 59, 58, 58, 56, 57, 4, 16, 8, 8, 8, 0, 44, 16, 5, 50, 50, 26, 16, 57, 38, 58, 47, 14, 44, 44, 0, 58, 47, 59, 38, 14, 58, 47, 50, 50, 57, 58, 56, 16, 58, 0, 53, 50, 50, 58, 56, 57, 38, 53, 41, 47, 44, 5, 47, 53, 0, 53, 53, 53, 57, 53, 50, 50, 59, 59, 59, 50, 59, 50, 53, 0, 50, 59, 59, 59, 38, 50, 59, 58, 58, 50, 38, 50, 53, 50, 0, 22, 58, 53, 22, 26, 31, 26, 58, 26, 14, 58, 53, 59, 22, 0, 26, 31, 26, 26, 8, 26, 56, 16, 58, 56, 57, 59, 58, 26, 0, 57, 53, 59, 57, 59, 57, 57, 47, 57, 53, 59, 53, 31, 57, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
