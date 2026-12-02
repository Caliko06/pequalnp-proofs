import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6880 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((584959956 : Nat) + (2759614815 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((584959956 : Nat) + (2759614815 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((584959956 : Nat) + (2759614815 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((584959956 : Nat) + (2759614815 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([45, 63, 29, 9, 40, 53, 58, 33, 51, 16, 23, 15, 10, 46, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 47, 13, 41, 44, 37, 62, 41, 59, 60, 55, 47, 47, 47, 62, 47, 0, 31, 59, 62, 55, 62, 59, 59, 62, 55, 47, 62, 62, 62, 13, 31, 0, 13, 60, 21, 62, 57, 59, 28, 31, 31, 31, 62, 62, 41, 59, 13, 0, 41, 57, 59, 41, 59, 24, 31, 13, 11, 47, 62, 44, 62, 60, 41, 0, 60, 56, 41, 59, 56, 62, 47, 42, 44, 62, 37, 55, 21, 57, 60, 0, 62, 49, 55, 49, 55, 55, 62, 62, 55, 62, 62, 62, 59, 56, 62, 0, 59, 59, 56, 62, 62, 42, 62, 62, 41, 59, 57, 41, 41, 49, 59, 0, 49, 49, 55, 47, 43, 47, 55, 59, 59, 59, 59, 59, 55, 59, 49, 0, 49, 55, 59, 59, 62, 55, 60, 62, 28, 24, 56, 49, 56, 49, 49, 0, 21, 31, 26, 62, 48, 55, 55, 31, 31, 62, 55, 62, 55, 55, 21, 0, 31, 31, 62, 55, 47, 47, 31, 13, 47, 55, 62, 47, 59, 31, 31, 0, 11, 47, 62, 47, 62, 31, 11, 42, 62, 42, 43, 59, 26, 31, 11, 0, 42, 62, 47, 62, 62, 47, 44, 62, 62, 47, 62, 62, 62, 47, 42, 0, 62, 62, 62, 62, 62, 62, 55, 62, 55, 55, 48, 55, 62, 62, 62, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
