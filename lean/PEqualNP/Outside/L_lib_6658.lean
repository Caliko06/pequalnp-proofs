import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6658 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2764143197 : Nat) + (224021684 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2764143197 : Nat) + (224021684 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2764143197 : Nat) + (224021684 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2764143197 : Nat) + (224021684 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([16, 26, 56, 39, 49, 3, 34, 9, 43, 46, 29, 23, 54, 36, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 24, 48, 55, 48, 19, 50, 25, 57, 62, 28, 21, 50, 48, 28, 24, 0, 24, 63, 57, 27, 50, 27, 27, 62, 30, 30, 62, 62, 30, 48, 24, 0, 63, 57, 57, 50, 57, 57, 62, 61, 63, 62, 60, 60, 55, 63, 63, 0, 55, 35, 38, 47, 47, 47, 63, 55, 55, 38, 47, 48, 57, 57, 55, 0, 35, 50, 57, 57, 63, 61, 55, 55, 53, 61, 19, 27, 57, 35, 35, 0, 35, 1, 35, 47, 27, 19, 55, 38, 15, 50, 50, 50, 38, 50, 35, 0, 41, 35, 38, 63, 55, 50, 38, 44, 25, 27, 57, 47, 57, 1, 41, 0, 41, 47, 25, 27, 63, 45, 8, 57, 27, 57, 47, 57, 35, 35, 41, 0, 47, 63, 63, 63, 47, 47, 62, 62, 62, 47, 63, 47, 38, 47, 47, 0, 63, 63, 62, 44, 44, 28, 30, 61, 63, 61, 27, 63, 25, 63, 63, 0, 21, 63, 61, 28, 21, 30, 63, 55, 55, 19, 55, 27, 63, 63, 21, 0, 55, 55, 30, 50, 62, 62, 55, 55, 55, 50, 63, 63, 62, 63, 55, 0, 38, 62, 48, 62, 60, 38, 53, 38, 38, 45, 47, 44, 61, 55, 38, 0, 44, 28, 30, 60, 47, 61, 15, 44, 8, 47, 44, 28, 30, 62, 44, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
