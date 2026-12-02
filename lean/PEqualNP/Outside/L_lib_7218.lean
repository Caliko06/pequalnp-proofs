import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7218 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2585694777 : Nat) + (2072355802 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2585694777 : Nat) + (2072355802 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2585694777 : Nat) + (2072355802 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2585694777 : Nat) + (2072355802 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([0, 5, 36, 55, 62, 3, 18, 33, 48, 40, 9, 17, 59, 61, 47, 31, 20] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 1, 32, 54, 58, 2, 16, 32, 32, 32, 8, 16, 58, 53, 46, 30, 16, 1, 0, 37, 53, 63, 7, 23, 37, 53, 44, 13, 21, 63, 53, 37, 29, 21, 32, 37, 0, 54, 54, 37, 54, 37, 52, 44, 44, 53, 63, 53, 46, 63, 52, 54, 53, 54, 0, 63, 51, 54, 53, 54, 63, 63, 53, 63, 63, 63, 63, 54, 58, 63, 54, 63, 0, 63, 58, 63, 58, 58, 63, 63, 63, 63, 63, 63, 54, 2, 7, 37, 51, 63, 0, 2, 1, 51, 43, 11, 1, 51, 63, 43, 23, 23, 16, 23, 54, 54, 58, 2, 0, 51, 16, 58, 26, 16, 58, 63, 63, 30, 22, 32, 37, 37, 53, 63, 1, 51, 0, 49, 32, 1, 49, 51, 53, 43, 63, 53, 32, 53, 52, 54, 58, 51, 16, 49, 0, 32, 49, 49, 58, 53, 63, 63, 52, 32, 44, 44, 63, 58, 43, 58, 32, 32, 0, 8, 49, 58, 44, 46, 63, 52, 8, 13, 44, 63, 63, 11, 26, 1, 49, 8, 0, 1, 43, 29, 43, 29, 29, 16, 21, 53, 53, 63, 1, 16, 49, 49, 49, 1, 0, 51, 53, 63, 29, 21, 58, 63, 63, 63, 63, 51, 58, 51, 58, 58, 43, 51, 0, 63, 63, 63, 63, 53, 53, 53, 63, 63, 63, 63, 53, 53, 44, 29, 53, 63, 0, 63, 63, 53, 46, 37, 46, 63, 63, 43, 63, 43, 63, 46, 43, 63, 63, 63, 0, 63, 63, 30, 29, 63, 63, 63, 23, 30, 63, 63, 63, 29, 29, 63, 63, 63, 0, 30, 16, 21, 52, 54, 54, 23, 22, 53, 52, 52, 29, 21, 63, 53, 63, 30, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
