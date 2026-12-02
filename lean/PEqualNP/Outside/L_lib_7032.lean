import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7032 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((286743651 : Nat) + (2247543417 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((286743651 : Nat) + (2247543417 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((286743651 : Nat) + (2247543417 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((286743651 : Nat) + (2247543417 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([35, 41, 11, 5, 12, 6, 47, 18, 0, 49, 58, 24, 36, 55] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 33, 3, 39, 45, 39, 39, 51, 34, 51, 59, 59, 39, 51, 33, 0, 9, 45, 45, 45, 45, 59, 40, 57, 59, 57, 45, 61, 3, 9, 0, 15, 15, 15, 15, 27, 9, 59, 59, 27, 45, 59, 39, 45, 15, 0, 13, 7, 45, 23, 4, 33, 62, 29, 4, 39, 45, 45, 15, 13, 0, 4, 45, 30, 8, 61, 62, 8, 44, 62, 39, 45, 15, 7, 4, 0, 39, 22, 4, 51, 62, 30, 4, 39, 39, 45, 15, 45, 45, 39, 0, 62, 45, 61, 62, 62, 45, 39, 51, 59, 27, 23, 30, 22, 62, 0, 2, 51, 26, 26, 48, 51, 34, 40, 9, 4, 8, 4, 45, 2, 0, 48, 48, 8, 4, 51, 51, 57, 59, 33, 61, 51, 61, 51, 48, 0, 59, 57, 48, 51, 59, 59, 59, 62, 62, 62, 62, 26, 48, 59, 0, 26, 62, 62, 59, 57, 27, 29, 8, 30, 62, 26, 8, 57, 26, 0, 60, 62, 39, 45, 45, 4, 44, 4, 45, 48, 4, 48, 62, 60, 0, 39, 51, 61, 59, 39, 62, 39, 39, 51, 51, 51, 62, 62, 39, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
