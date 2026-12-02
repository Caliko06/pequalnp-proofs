import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6878 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((561810594 : Nat) + (2543989487 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((561810594 : Nat) + (2543989487 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((561810594 : Nat) + (2543989487 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((561810594 : Nat) + (2543989487 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([10, 15, 19, 22, 24, 58, 29, 60, 63, 32, 38, 1, 45, 53, 57] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 14, 27, 30, 26, 42, 31, 62, 62, 42, 46, 9, 47, 62, 59, 14, 0, 31, 31, 31, 62, 31, 62, 47, 47, 47, 13, 47, 61, 61, 27, 31, 0, 23, 27, 59, 31, 62, 59, 51, 54, 17, 61, 51, 59, 30, 31, 23, 0, 30, 62, 31, 62, 62, 54, 54, 23, 62, 54, 62, 26, 31, 27, 30, 0, 26, 28, 28, 62, 48, 62, 25, 61, 61, 25, 42, 62, 59, 62, 26, 0, 62, 62, 62, 50, 62, 59, 62, 62, 59, 31, 31, 31, 31, 28, 62, 0, 61, 61, 61, 62, 25, 61, 61, 61, 62, 62, 62, 62, 28, 62, 61, 0, 62, 52, 62, 61, 61, 61, 61, 62, 47, 59, 62, 62, 62, 61, 62, 0, 62, 62, 61, 61, 61, 61, 42, 47, 51, 54, 48, 50, 61, 52, 62, 0, 36, 0, 40, 52, 48, 46, 47, 54, 54, 62, 62, 62, 62, 62, 36, 0, 36, 47, 54, 62, 9, 13, 17, 23, 25, 59, 25, 61, 61, 0, 36, 0, 13, 17, 25, 47, 47, 61, 62, 61, 62, 61, 61, 61, 40, 47, 13, 0, 61, 61, 62, 61, 51, 54, 61, 62, 61, 61, 61, 52, 54, 17, 61, 0, 61, 59, 61, 59, 62, 25, 59, 61, 61, 61, 48, 62, 25, 61, 61, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
