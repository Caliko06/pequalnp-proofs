import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7214 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2104528913 : Nat) + (2039163511 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2104528913 : Nat) + (2039163511 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2104528913 : Nat) + (2039163511 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2104528913 : Nat) + (2039163511 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([15, 55, 27, 43, 0, 34, 37, 49, 12, 21, 22, 61, 62, 24] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 31, 47, 14, 47, 47, 63, 14, 31, 31, 63, 63, 31, 63, 0, 63, 63, 54, 54, 53, 53, 63, 53, 54, 63, 63, 63, 31, 63, 0, 11, 25, 58, 63, 57, 31, 31, 31, 63, 63, 25, 47, 63, 11, 0, 42, 42, 47, 57, 47, 63, 63, 63, 63, 58, 14, 54, 25, 42, 0, 2, 5, 17, 8, 17, 18, 57, 58, 16, 47, 54, 58, 42, 2, 0, 39, 50, 46, 54, 54, 63, 58, 58, 47, 53, 63, 47, 5, 39, 0, 53, 44, 53, 54, 53, 63, 57, 63, 53, 57, 57, 17, 50, 53, 0, 57, 53, 54, 57, 63, 57, 14, 63, 31, 47, 8, 46, 44, 57, 0, 13, 14, 44, 46, 8, 31, 53, 31, 63, 17, 54, 53, 53, 13, 0, 23, 53, 63, 25, 31, 54, 31, 63, 18, 54, 54, 54, 14, 23, 0, 63, 54, 18, 63, 63, 63, 63, 57, 63, 53, 57, 44, 53, 63, 0, 63, 57, 63, 63, 63, 63, 58, 58, 63, 63, 46, 63, 54, 63, 0, 58, 31, 63, 25, 58, 16, 58, 57, 57, 8, 25, 18, 57, 58, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
