import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7176 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3538787634 : Nat) + (2486916059 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3538787634 : Nat) + (2486916059 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3538787634 : Nat) + (2486916059 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3538787634 : Nat) + (2486916059 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([25, 58, 63, 15, 10, 1, 16, 21, 19, 30, 39, 41, 49, 46, 4, 60] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 61, 29, 27, 17, 24, 29, 27, 29, 61, 57, 57, 62, 29, 61, 59, 0, 62, 62, 42, 59, 56, 62, 59, 62, 62, 59, 59, 62, 62, 62, 61, 62, 0, 47, 62, 61, 62, 61, 59, 62, 55, 61, 61, 62, 62, 62, 29, 62, 47, 0, 14, 13, 29, 29, 27, 14, 47, 47, 61, 47, 14, 62, 27, 42, 62, 14, 0, 9, 26, 29, 27, 26, 47, 43, 59, 42, 14, 62, 17, 59, 61, 13, 9, 0, 17, 17, 17, 29, 37, 9, 17, 47, 0, 61, 24, 56, 62, 29, 26, 17, 0, 20, 17, 26, 55, 57, 17, 62, 20, 56, 29, 62, 61, 29, 29, 17, 20, 0, 17, 29, 55, 61, 17, 62, 20, 61, 27, 59, 59, 27, 27, 17, 17, 17, 0, 27, 55, 59, 17, 62, 20, 62, 29, 62, 62, 14, 26, 29, 26, 29, 27, 0, 62, 62, 62, 62, 20, 62, 61, 62, 55, 47, 47, 37, 55, 55, 55, 62, 0, 47, 55, 47, 37, 62, 57, 59, 61, 47, 43, 9, 57, 61, 59, 62, 47, 0, 57, 47, 45, 61, 57, 59, 61, 61, 59, 17, 17, 17, 17, 62, 55, 57, 0, 62, 37, 61, 62, 62, 62, 47, 42, 47, 62, 62, 62, 62, 47, 47, 62, 0, 14, 62, 29, 62, 62, 14, 14, 0, 20, 20, 20, 20, 37, 45, 37, 14, 0, 20, 61, 62, 62, 62, 62, 61, 56, 61, 62, 62, 62, 61, 61, 62, 20, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
