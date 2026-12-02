import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6740 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((519184554 : Nat) + (3978260871 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((519184554 : Nat) + (3978260871 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((519184554 : Nat) + (3978260871 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((519184554 : Nat) + (3978260871 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([28, 39, 52, 3, 13, 61, 22, 34, 33, 25, 26, 51, 56, 62, 44] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 60, 60, 31, 29, 60, 30, 60, 60, 29, 30, 60, 60, 60, 60, 60, 0, 55, 35, 47, 55, 55, 38, 37, 57, 55, 55, 60, 55, 47, 60, 55, 0, 55, 60, 60, 54, 54, 53, 60, 60, 55, 60, 60, 60, 31, 35, 55, 0, 15, 57, 19, 35, 35, 19, 19, 35, 57, 55, 47, 29, 47, 60, 15, 0, 29, 31, 47, 41, 29, 31, 57, 60, 60, 12, 60, 55, 60, 57, 29, 0, 60, 60, 57, 57, 60, 57, 60, 60, 60, 30, 55, 54, 19, 31, 60, 0, 54, 55, 31, 30, 55, 60, 54, 60, 60, 38, 54, 35, 47, 60, 54, 0, 35, 57, 42, 35, 42, 54, 42, 60, 37, 53, 35, 41, 57, 55, 35, 0, 57, 57, 35, 57, 60, 41, 29, 57, 60, 19, 29, 57, 31, 57, 57, 0, 24, 57, 57, 60, 60, 30, 55, 60, 19, 31, 60, 30, 42, 57, 24, 0, 19, 24, 30, 60, 60, 55, 55, 35, 57, 57, 55, 35, 35, 57, 19, 0, 57, 55, 60, 60, 60, 60, 57, 60, 60, 60, 42, 57, 57, 24, 57, 0, 60, 60, 60, 55, 60, 55, 60, 60, 54, 54, 60, 60, 30, 55, 60, 0, 60, 60, 47, 60, 47, 12, 60, 60, 42, 41, 60, 60, 60, 60, 60, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
