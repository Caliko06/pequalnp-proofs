import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7226 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2062527757 : Nat) + (3844998125 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2062527757 : Nat) + (3844998125 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2062527757 : Nat) + (3844998125 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2062527757 : Nat) + (3844998125 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([41, 56, 13, 28, 62, 37, 61, 38, 32, 10, 16, 49, 50, 25, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 45, 60, 60, 45, 57, 47, 33, 43, 57, 57, 59, 57, 60, 57, 0, 60, 60, 60, 60, 60, 60, 48, 42, 48, 57, 48, 57, 60, 45, 60, 0, 12, 60, 45, 45, 47, 45, 14, 24, 57, 60, 9, 31, 60, 60, 12, 0, 60, 60, 60, 60, 60, 26, 24, 60, 60, 24, 20, 60, 60, 60, 60, 0, 60, 60, 54, 60, 46, 60, 60, 54, 60, 54, 45, 60, 45, 60, 60, 0, 45, 36, 36, 47, 52, 33, 55, 57, 55, 57, 60, 45, 60, 60, 45, 0, 60, 60, 60, 60, 57, 60, 57, 60, 47, 60, 47, 60, 54, 36, 60, 0, 36, 46, 54, 55, 54, 60, 54, 33, 48, 45, 60, 60, 36, 60, 36, 0, 42, 48, 48, 48, 57, 54, 43, 42, 14, 26, 46, 47, 60, 46, 42, 0, 26, 59, 42, 26, 26, 57, 48, 24, 24, 60, 52, 60, 54, 48, 26, 0, 48, 48, 24, 20, 57, 57, 57, 60, 60, 33, 57, 55, 48, 59, 48, 0, 48, 57, 55, 59, 48, 60, 60, 54, 55, 60, 54, 48, 42, 48, 48, 0, 59, 54, 57, 57, 9, 24, 60, 57, 57, 60, 57, 26, 24, 57, 59, 0, 31, 60, 60, 31, 20, 54, 55, 60, 54, 54, 26, 20, 55, 54, 31, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
