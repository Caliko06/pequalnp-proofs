import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6476 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1562473595 : Nat) + (4014774196 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1562473595 : Nat) + (4014774196 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1562473595 : Nat) + (4014774196 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1562473595 : Nat) + (4014774196 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([3, 21, 0, 13, 6, 37, 44, 47, 41, 61, 51, 34, 54, 27, 10, 24] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 23, 2, 15, 7, 35, 46, 43, 43, 55, 35, 35, 55, 19, 11, 25, 23, 0, 20, 29, 23, 53, 60, 55, 53, 53, 55, 55, 55, 31, 31, 29, 2, 20, 0, 9, 2, 33, 32, 46, 33, 60, 49, 32, 52, 25, 8, 8, 15, 29, 9, 0, 15, 45, 45, 45, 45, 45, 55, 46, 60, 31, 15, 29, 7, 23, 2, 15, 0, 38, 46, 46, 46, 60, 55, 38, 38, 31, 2, 22, 35, 53, 33, 45, 38, 0, 45, 45, 45, 53, 55, 38, 55, 55, 46, 60, 46, 60, 32, 45, 46, 45, 0, 46, 45, 60, 60, 46, 60, 60, 46, 60, 43, 55, 46, 45, 46, 45, 46, 0, 45, 45, 55, 46, 55, 43, 46, 60, 43, 53, 33, 45, 46, 45, 45, 45, 0, 45, 49, 43, 60, 43, 43, 25, 55, 53, 60, 45, 60, 53, 60, 45, 45, 0, 55, 60, 60, 31, 60, 60, 35, 55, 49, 55, 55, 55, 60, 55, 49, 55, 0, 35, 55, 19, 43, 49, 35, 55, 32, 46, 38, 38, 46, 46, 43, 60, 35, 0, 38, 43, 2, 48, 55, 55, 52, 60, 38, 55, 60, 55, 60, 60, 55, 38, 0, 55, 46, 60, 19, 31, 25, 31, 31, 55, 60, 43, 43, 31, 19, 43, 55, 0, 11, 25, 11, 31, 8, 15, 2, 46, 46, 46, 43, 60, 43, 2, 46, 11, 0, 8, 25, 29, 8, 29, 22, 60, 60, 60, 25, 60, 49, 48, 60, 25, 8, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
