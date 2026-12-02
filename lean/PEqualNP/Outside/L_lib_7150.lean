import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7150 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1528631661 : Nat) + (2773915918 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1528631661 : Nat) + (2773915918 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1528631661 : Nat) + (2773915918 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1528631661 : Nat) + (2773915918 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([5, 6, 30, 49, 61, 47, 25, 35, 19, 0, 20, 54, 58, 40] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 7, 31, 53, 53, 45, 29, 39, 23, 4, 21, 55, 62, 45, 7, 0, 22, 55, 62, 46, 31, 39, 23, 4, 22, 38, 62, 46, 31, 22, 0, 62, 62, 62, 31, 62, 31, 26, 22, 62, 62, 62, 53, 55, 62, 0, 57, 59, 57, 51, 51, 48, 53, 55, 59, 57, 53, 62, 62, 57, 0, 45, 57, 59, 59, 60, 60, 62, 62, 60, 45, 46, 62, 59, 45, 0, 59, 39, 59, 46, 62, 62, 62, 46, 29, 31, 31, 57, 57, 59, 0, 59, 17, 17, 29, 62, 59, 57, 39, 39, 62, 51, 59, 39, 59, 0, 51, 32, 55, 55, 59, 42, 23, 23, 31, 51, 59, 59, 17, 51, 0, 17, 23, 55, 59, 59, 4, 4, 26, 48, 60, 46, 17, 32, 17, 0, 4, 48, 48, 32, 21, 22, 22, 53, 60, 62, 29, 55, 23, 4, 0, 22, 62, 60, 55, 38, 62, 55, 62, 62, 62, 55, 55, 48, 22, 0, 62, 62, 62, 62, 62, 59, 62, 62, 59, 59, 59, 48, 62, 62, 0, 42, 45, 46, 62, 57, 60, 46, 57, 42, 59, 32, 60, 62, 42, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
