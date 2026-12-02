import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7170 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3210401185 : Nat) + (1709388839 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3210401185 : Nat) + (1709388839 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3210401185 : Nat) + (1709388839 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3210401185 : Nat) + (1709388839 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([0, 34, 5, 15, 22, 55, 62, 33, 44, 61, 10, 56, 28, 27] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 4, 13, 18, 52, 60, 1, 40, 60, 2, 40, 16, 18, 2, 0, 39, 47, 50, 51, 50, 35, 46, 63, 2, 50, 60, 59, 4, 39, 0, 13, 23, 39, 63, 1, 36, 21, 13, 60, 21, 23, 13, 47, 13, 0, 30, 63, 63, 47, 47, 63, 11, 63, 30, 11, 18, 50, 23, 30, 0, 23, 30, 52, 60, 63, 30, 60, 30, 30, 52, 51, 39, 63, 23, 0, 63, 51, 63, 63, 63, 63, 63, 63, 60, 50, 63, 63, 30, 63, 0, 63, 60, 63, 46, 60, 60, 63, 1, 35, 1, 47, 52, 51, 63, 0, 41, 57, 43, 57, 60, 59, 40, 46, 36, 47, 60, 63, 60, 41, 0, 60, 46, 60, 60, 63, 60, 63, 21, 63, 63, 63, 63, 57, 60, 0, 63, 60, 60, 63, 2, 2, 13, 11, 30, 63, 46, 43, 46, 63, 0, 40, 30, 11, 40, 50, 60, 63, 60, 63, 60, 57, 60, 60, 40, 0, 60, 59, 16, 60, 21, 30, 30, 63, 60, 60, 60, 60, 30, 60, 0, 30, 18, 59, 23, 11, 30, 63, 63, 59, 63, 63, 11, 59, 30, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
