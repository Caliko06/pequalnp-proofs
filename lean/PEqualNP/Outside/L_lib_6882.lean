import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6882 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3649527926 : Nat) + (344705777 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3649527926 : Nat) + (344705777 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3649527926 : Nat) + (344705777 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3649527926 : Nat) + (344705777 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([58, 13, 1, 27, 23, 41, 51, 60, 24, 48, 18, 30, 47, 37, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 59, 59, 63, 59, 59, 62, 56, 56, 50, 62, 63, 63, 62, 63, 0, 9, 29, 29, 45, 63, 61, 29, 61, 29, 29, 45, 45, 15, 59, 9, 0, 25, 21, 33, 35, 61, 25, 33, 19, 29, 45, 33, 7, 59, 29, 25, 0, 19, 59, 59, 63, 26, 59, 26, 26, 63, 63, 26, 63, 29, 21, 19, 0, 63, 19, 63, 29, 54, 22, 22, 63, 53, 22, 59, 45, 33, 59, 63, 0, 59, 61, 57, 57, 59, 63, 45, 45, 45, 59, 63, 35, 59, 19, 59, 0, 63, 59, 50, 50, 63, 63, 53, 54, 62, 61, 61, 63, 63, 61, 63, 0, 56, 56, 62, 62, 63, 61, 62, 56, 29, 25, 26, 29, 57, 59, 56, 0, 56, 26, 26, 63, 61, 26, 56, 61, 33, 59, 54, 57, 50, 56, 56, 0, 50, 62, 63, 53, 54, 50, 29, 19, 26, 22, 59, 50, 62, 26, 50, 0, 26, 63, 54, 22, 62, 29, 29, 26, 22, 63, 63, 62, 26, 62, 26, 0, 63, 63, 22, 63, 45, 45, 63, 63, 45, 63, 63, 63, 63, 63, 63, 0, 45, 15, 63, 45, 33, 63, 53, 45, 53, 61, 61, 53, 54, 63, 45, 0, 7, 62, 15, 7, 26, 22, 45, 54, 62, 26, 54, 22, 22, 15, 7, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
