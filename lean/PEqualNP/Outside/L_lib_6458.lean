import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6458 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4146730921 : Nat) + (4141781084 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4146730921 : Nat) + (4141781084 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4146730921 : Nat) + (4141781084 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4146730921 : Nat) + (4141781084 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([0, 47, 7, 9, 10, 21, 57, 19, 34, 55, 58, 31, 12, 36] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 46, 6, 1, 2, 20, 56, 18, 32, 53, 56, 27, 4, 32, 46, 0, 39, 45, 46, 53, 59, 59, 46, 39, 59, 15, 46, 46, 6, 39, 0, 15, 15, 23, 59, 23, 39, 39, 59, 23, 15, 39, 1, 45, 15, 0, 11, 13, 41, 27, 43, 59, 59, 27, 13, 45, 2, 46, 15, 11, 0, 27, 59, 27, 42, 59, 42, 27, 14, 46, 20, 53, 23, 13, 27, 0, 53, 23, 53, 53, 59, 23, 20, 53, 56, 59, 59, 41, 59, 53, 0, 59, 59, 59, 59, 59, 56, 56, 18, 59, 23, 27, 27, 23, 59, 0, 18, 23, 59, 27, 27, 53, 32, 46, 39, 43, 42, 53, 59, 18, 0, 39, 42, 59, 46, 32, 53, 39, 39, 59, 59, 53, 59, 23, 39, 0, 59, 23, 53, 53, 56, 59, 59, 59, 42, 59, 59, 59, 42, 59, 0, 59, 56, 56, 27, 15, 23, 27, 27, 23, 59, 27, 59, 23, 59, 0, 15, 53, 4, 46, 15, 13, 14, 20, 56, 27, 46, 53, 56, 15, 0, 4, 32, 46, 39, 45, 46, 53, 56, 53, 32, 53, 56, 53, 4, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
