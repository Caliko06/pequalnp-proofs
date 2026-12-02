import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6324 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((603643282 : Nat) + (1912049210 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((603643282 : Nat) + (1912049210 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((603643282 : Nat) + (1912049210 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((603643282 : Nat) + (1912049210 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([7, 19, 1, 25, 35, 47, 42, 8, 4, 37, 61, 56, 50, 62, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 3, 5, 31, 39, 39, 46, 13, 6, 39, 63, 63, 51, 63, 6, 3, 0, 3, 27, 51, 63, 59, 27, 18, 51, 63, 59, 51, 63, 18, 5, 3, 0, 9, 3, 45, 40, 9, 5, 5, 57, 57, 51, 63, 18, 31, 27, 9, 0, 59, 63, 59, 9, 28, 57, 57, 57, 59, 63, 31, 39, 51, 3, 59, 0, 39, 34, 40, 39, 39, 63, 59, 51, 63, 51, 39, 63, 45, 63, 39, 0, 46, 46, 46, 45, 63, 63, 63, 63, 63, 46, 59, 40, 59, 34, 46, 0, 40, 46, 46, 63, 58, 58, 58, 58, 13, 27, 9, 9, 40, 46, 40, 0, 0, 45, 57, 40, 58, 58, 30, 6, 18, 5, 28, 39, 46, 46, 0, 0, 5, 45, 44, 38, 46, 6, 39, 51, 5, 57, 39, 45, 46, 45, 5, 0, 45, 57, 51, 63, 39, 63, 63, 57, 57, 63, 63, 63, 57, 45, 45, 0, 57, 63, 63, 63, 63, 59, 57, 57, 59, 63, 58, 40, 44, 57, 57, 0, 58, 58, 58, 51, 51, 51, 59, 51, 63, 58, 58, 38, 51, 63, 58, 0, 58, 18, 63, 63, 63, 63, 63, 63, 58, 58, 46, 63, 63, 58, 58, 0, 30, 6, 18, 18, 31, 51, 63, 58, 30, 6, 39, 63, 58, 18, 30, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
