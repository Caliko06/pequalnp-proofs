import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7272 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3680364039 : Nat) + (3673273675 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3680364039 : Nat) + (3673273675 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3680364039 : Nat) + (3673273675 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3680364039 : Nat) + (3673273675 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([35, 38, 19, 42, 2, 1, 44, 13, 57, 14, 48, 53, 24, 22, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 39, 51, 43, 34, 3, 46, 43, 51, 46, 51, 51, 58, 51, 51, 39, 0, 51, 46, 34, 39, 46, 46, 61, 46, 50, 39, 58, 6, 46, 51, 51, 0, 58, 3, 17, 61, 29, 51, 26, 51, 51, 26, 23, 51, 43, 46, 58, 0, 34, 43, 46, 46, 58, 46, 58, 61, 58, 58, 58, 34, 34, 3, 34, 0, 3, 46, 12, 58, 6, 50, 51, 26, 6, 58, 3, 39, 17, 43, 3, 0, 41, 5, 49, 12, 49, 49, 17, 23, 61, 46, 46, 61, 46, 46, 41, 0, 12, 61, 46, 56, 61, 56, 46, 61, 43, 46, 29, 46, 12, 5, 12, 0, 61, 12, 61, 61, 29, 29, 61, 51, 61, 51, 58, 58, 49, 61, 61, 0, 61, 56, 61, 56, 61, 61, 46, 46, 26, 46, 6, 12, 46, 12, 61, 0, 58, 61, 26, 6, 46, 51, 50, 51, 58, 50, 49, 56, 61, 56, 58, 0, 49, 56, 50, 61, 51, 39, 51, 61, 51, 49, 61, 61, 61, 61, 49, 0, 61, 23, 61, 58, 58, 26, 58, 26, 17, 56, 29, 56, 26, 56, 61, 0, 26, 61, 51, 6, 23, 58, 6, 23, 46, 29, 61, 6, 50, 23, 26, 0, 23, 51, 46, 51, 58, 58, 61, 61, 61, 61, 46, 61, 61, 61, 23, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
