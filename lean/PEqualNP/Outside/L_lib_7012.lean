import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7012 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3157894440 : Nat) + (1587293174 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3157894440 : Nat) + (1587293174 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3157894440 : Nat) + (1587293174 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3157894440 : Nat) + (1587293174 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([3, 16, 10, 40, 33, 34, 36, 55, 43, 27, 62, 15, 28, 5] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 18, 11, 42, 35, 35, 35, 35, 35, 11, 63, 11, 30, 7, 18, 0, 24, 56, 49, 48, 48, 54, 56, 25, 56, 30, 24, 17, 11, 24, 0, 42, 42, 42, 46, 63, 42, 11, 46, 14, 30, 14, 42, 56, 42, 0, 32, 42, 44, 63, 42, 56, 56, 47, 56, 44, 35, 49, 42, 32, 0, 35, 32, 53, 35, 49, 63, 47, 61, 1, 35, 48, 42, 42, 35, 0, 32, 54, 42, 42, 54, 47, 56, 35, 35, 48, 46, 44, 32, 32, 0, 54, 47, 63, 54, 47, 44, 4, 35, 54, 63, 63, 53, 54, 54, 0, 63, 63, 63, 63, 63, 53, 35, 56, 42, 42, 35, 42, 47, 63, 0, 11, 63, 47, 63, 47, 11, 25, 11, 56, 49, 42, 63, 63, 11, 0, 63, 11, 30, 25, 63, 56, 46, 56, 63, 54, 54, 63, 63, 63, 0, 63, 30, 63, 11, 30, 14, 47, 47, 47, 47, 63, 47, 11, 63, 0, 30, 7, 30, 24, 30, 56, 61, 56, 44, 63, 63, 30, 30, 30, 0, 12, 7, 17, 14, 44, 1, 35, 4, 53, 47, 25, 63, 7, 12, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
