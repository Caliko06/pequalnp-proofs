import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6936 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2247234727 : Nat) + (2381234457 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2247234727 : Nat) + (2381234457 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2247234727 : Nat) + (2381234457 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2247234727 : Nat) + (2381234457 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([12, 35, 36, 40, 46, 0, 10, 24, 7, 20, 17, 54, 59, 31] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 45, 44, 44, 44, 8, 14, 28, 15, 28, 29, 62, 62, 30, 45, 0, 39, 43, 43, 34, 43, 57, 39, 52, 33, 39, 43, 43, 44, 39, 0, 44, 44, 4, 44, 60, 39, 52, 52, 52, 62, 62, 44, 43, 44, 0, 44, 8, 42, 8, 45, 60, 57, 62, 57, 62, 44, 43, 44, 44, 0, 44, 42, 62, 39, 62, 62, 62, 62, 62, 8, 34, 4, 8, 44, 0, 8, 16, 6, 16, 16, 52, 57, 30, 14, 43, 44, 42, 42, 8, 0, 8, 15, 30, 27, 62, 43, 30, 28, 57, 60, 8, 62, 16, 8, 0, 30, 28, 25, 62, 57, 30, 15, 39, 39, 45, 39, 6, 15, 30, 0, 6, 19, 39, 43, 15, 28, 52, 52, 60, 62, 16, 30, 28, 6, 0, 16, 52, 62, 30, 29, 33, 52, 57, 62, 16, 27, 25, 19, 16, 0, 52, 57, 29, 62, 39, 52, 62, 62, 52, 62, 62, 39, 52, 52, 0, 62, 62, 62, 43, 62, 57, 62, 57, 43, 57, 43, 62, 57, 62, 0, 27, 30, 43, 62, 62, 62, 30, 30, 30, 15, 30, 29, 62, 27, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
