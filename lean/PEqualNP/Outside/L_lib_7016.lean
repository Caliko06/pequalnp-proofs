import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7016 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3294701741 : Nat) + (1926733788 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3294701741 : Nat) + (1926733788 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3294701741 : Nat) + (1926733788 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3294701741 : Nat) + (1926733788 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([13, 21, 26, 31, 16, 49, 61, 22, 55, 36, 50, 2, 7, 11, 47, 40] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 29, 29, 29, 29, 53, 45, 29, 63, 45, 63, 15, 15, 15, 45, 45, 29, 0, 29, 29, 20, 53, 53, 23, 53, 53, 53, 23, 23, 29, 63, 56, 29, 29, 0, 27, 24, 59, 63, 18, 63, 58, 58, 18, 27, 27, 63, 58, 29, 29, 27, 0, 29, 63, 63, 23, 63, 63, 63, 27, 23, 27, 63, 63, 29, 20, 24, 29, 0, 17, 56, 20, 53, 32, 18, 18, 23, 27, 63, 56, 53, 53, 59, 63, 17, 0, 53, 53, 53, 53, 51, 51, 53, 59, 63, 56, 45, 53, 63, 63, 56, 53, 0, 63, 63, 53, 63, 63, 63, 63, 63, 56, 29, 23, 18, 23, 20, 53, 63, 0, 23, 20, 18, 18, 23, 27, 63, 58, 63, 53, 63, 63, 53, 53, 63, 23, 0, 53, 51, 51, 23, 63, 63, 63, 45, 53, 58, 63, 32, 53, 53, 20, 53, 0, 32, 32, 37, 46, 46, 32, 63, 53, 58, 63, 18, 51, 63, 18, 51, 32, 0, 18, 51, 59, 63, 58, 15, 23, 18, 27, 18, 51, 63, 18, 51, 32, 18, 0, 6, 10, 46, 32, 15, 23, 27, 23, 23, 53, 63, 23, 23, 37, 51, 6, 0, 15, 15, 46, 15, 29, 27, 27, 27, 59, 63, 27, 63, 46, 59, 10, 15, 0, 15, 10, 45, 63, 63, 63, 63, 63, 63, 63, 63, 46, 63, 46, 15, 15, 0, 46, 45, 56, 58, 63, 56, 56, 56, 58, 63, 32, 58, 32, 46, 10, 46, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
