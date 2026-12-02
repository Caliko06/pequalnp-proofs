import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7060 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((107797719 : Nat) + (3663566798 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((107797719 : Nat) + (3663566798 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((107797719 : Nat) + (3663566798 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((107797719 : Nat) + (3663566798 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([21, 25, 1, 41, 44, 59, 19, 26, 42, 35, 4, 11, 7, 22, 48, 62] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 29, 17, 61, 61, 61, 23, 31, 61, 55, 20, 31, 23, 23, 53, 61, 29, 0, 17, 9, 61, 27, 27, 27, 58, 49, 29, 27, 31, 31, 56, 61, 17, 17, 0, 9, 45, 49, 17, 27, 43, 3, 5, 9, 5, 23, 49, 61, 61, 9, 9, 0, 45, 43, 49, 58, 43, 43, 45, 43, 45, 61, 56, 61, 61, 61, 45, 45, 0, 61, 61, 58, 46, 46, 36, 46, 46, 46, 56, 46, 61, 27, 49, 43, 61, 0, 27, 58, 58, 43, 61, 43, 55, 58, 58, 58, 23, 27, 17, 49, 61, 27, 0, 27, 58, 3, 23, 27, 23, 23, 49, 58, 31, 27, 27, 58, 58, 58, 27, 0, 58, 58, 30, 27, 31, 30, 58, 58, 61, 58, 43, 43, 46, 58, 58, 58, 0, 43, 46, 43, 46, 58, 58, 58, 55, 49, 3, 43, 46, 43, 3, 58, 43, 0, 37, 43, 3, 55, 49, 58, 20, 29, 5, 45, 36, 61, 23, 30, 46, 37, 0, 13, 5, 20, 36, 46, 31, 27, 9, 43, 46, 43, 27, 27, 43, 43, 13, 0, 3, 31, 58, 58, 23, 31, 5, 45, 46, 55, 23, 31, 46, 3, 5, 3, 0, 23, 55, 55, 23, 31, 23, 61, 46, 58, 23, 30, 58, 55, 20, 31, 23, 0, 20, 30, 53, 56, 49, 56, 56, 58, 49, 58, 58, 49, 36, 58, 55, 20, 0, 58, 61, 61, 61, 61, 46, 58, 58, 58, 58, 58, 46, 58, 55, 30, 58, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
