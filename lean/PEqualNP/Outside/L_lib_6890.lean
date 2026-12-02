import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6890 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((311257706 : Nat) + (3924724434 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((311257706 : Nat) + (3924724434 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((311257706 : Nat) + (3924724434 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((311257706 : Nat) + (3924724434 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([28, 56, 14, 16, 25, 36, 5, 3, 41, 23, 49, 50, 61, 62, 59, 39] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 60, 30, 24, 29, 60, 29, 31, 60, 31, 60, 60, 60, 60, 60, 60, 60, 0, 60, 48, 57, 60, 60, 58, 57, 60, 57, 58, 60, 60, 58, 60, 30, 60, 0, 30, 31, 46, 15, 15, 46, 31, 60, 58, 60, 46, 58, 46, 24, 48, 30, 0, 24, 52, 21, 17, 57, 22, 48, 48, 60, 60, 58, 52, 29, 57, 31, 24, 0, 60, 29, 27, 57, 31, 57, 58, 57, 60, 57, 57, 60, 60, 46, 52, 60, 0, 37, 37, 45, 52, 52, 52, 60, 60, 60, 37, 29, 60, 15, 21, 29, 37, 0, 7, 45, 21, 37, 52, 45, 60, 57, 37, 31, 58, 15, 17, 27, 37, 7, 0, 35, 7, 35, 35, 57, 58, 35, 35, 60, 57, 46, 57, 57, 45, 45, 35, 0, 57, 57, 58, 57, 60, 57, 45, 31, 60, 31, 22, 31, 52, 21, 7, 57, 0, 21, 22, 31, 31, 31, 7, 60, 57, 60, 48, 57, 52, 37, 35, 57, 21, 0, 48, 57, 60, 57, 37, 60, 58, 58, 48, 58, 52, 52, 35, 58, 22, 48, 0, 60, 58, 58, 35, 60, 60, 60, 60, 57, 60, 45, 57, 57, 31, 57, 60, 0, 60, 57, 45, 60, 60, 46, 60, 60, 60, 60, 58, 60, 31, 60, 58, 60, 0, 58, 46, 60, 58, 58, 58, 57, 60, 57, 35, 57, 31, 57, 58, 57, 58, 0, 35, 60, 60, 46, 52, 57, 37, 37, 35, 45, 7, 37, 35, 45, 46, 35, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
