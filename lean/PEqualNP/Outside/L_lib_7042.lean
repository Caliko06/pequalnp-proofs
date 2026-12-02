import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7042 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3889835386 : Nat) + (159048768 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3889835386 : Nat) + (159048768 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3889835386 : Nat) + (159048768 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3889835386 : Nat) + (159048768 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([56, 59, 8, 11, 42, 47, 13, 25, 1, 49, 4, 38, 52, 23] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 40, 58, 58, 63, 61, 57, 57, 57, 60, 62, 60, 63, 58, 0, 58, 43, 58, 63, 63, 57, 57, 57, 63, 63, 63, 63, 40, 58, 0, 9, 40, 44, 12, 9, 9, 57, 12, 44, 60, 28, 58, 43, 9, 0, 43, 43, 15, 27, 9, 57, 15, 43, 63, 27, 58, 58, 40, 43, 0, 43, 44, 58, 43, 58, 44, 34, 62, 63, 63, 63, 44, 43, 43, 0, 15, 63, 43, 63, 44, 39, 63, 63, 61, 63, 12, 15, 44, 15, 0, 9, 9, 61, 12, 44, 61, 21, 57, 57, 9, 27, 58, 63, 9, 0, 9, 57, 28, 63, 61, 27, 57, 57, 9, 9, 43, 43, 9, 9, 0, 33, 0, 39, 48, 21, 57, 57, 57, 57, 58, 63, 61, 57, 33, 0, 48, 55, 48, 55, 60, 63, 12, 15, 44, 44, 12, 28, 0, 48, 0, 36, 36, 21, 62, 63, 44, 43, 34, 39, 44, 63, 39, 55, 36, 0, 36, 55, 60, 63, 60, 63, 62, 63, 61, 61, 48, 48, 36, 36, 0, 55, 63, 63, 28, 27, 63, 63, 21, 27, 21, 55, 21, 55, 55, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
