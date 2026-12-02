import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7146 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4074549341 : Nat) + (3048652488 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4074549341 : Nat) + (3048652488 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4074549341 : Nat) + (3048652488 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4074549341 : Nat) + (3048652488 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([25, 49, 38, 0, 42, 50, 56, 35, 41, 19, 52, 30, 55, 15, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 62, 24, 59, 59, 57, 59, 57, 27, 57, 27, 59, 27, 24, 57, 0, 54, 48, 59, 51, 57, 51, 57, 51, 48, 62, 51, 59, 57, 62, 54, 0, 36, 46, 54, 62, 34, 46, 54, 54, 62, 54, 46, 46, 24, 48, 36, 0, 40, 48, 48, 34, 40, 17, 48, 26, 54, 14, 8, 59, 59, 46, 40, 0, 34, 40, 34, 40, 59, 62, 62, 62, 46, 46, 59, 51, 54, 48, 34, 0, 48, 51, 59, 51, 54, 62, 54, 62, 62, 57, 57, 62, 48, 40, 48, 0, 59, 57, 59, 48, 62, 62, 62, 40, 59, 51, 34, 34, 34, 51, 59, 0, 33, 51, 54, 62, 51, 11, 46, 57, 57, 46, 40, 40, 59, 57, 33, 0, 59, 57, 62, 59, 11, 40, 27, 51, 54, 17, 59, 51, 59, 51, 59, 0, 54, 27, 51, 27, 27, 57, 48, 54, 48, 62, 54, 48, 54, 57, 54, 0, 62, 54, 62, 36, 27, 62, 62, 26, 62, 62, 62, 62, 62, 27, 62, 0, 62, 14, 14, 59, 51, 54, 54, 62, 54, 62, 51, 59, 51, 54, 62, 0, 7, 62, 27, 59, 46, 14, 46, 62, 62, 11, 11, 27, 62, 14, 7, 0, 14, 24, 57, 46, 8, 46, 62, 40, 46, 40, 27, 36, 14, 62, 14, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
