import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7110 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4120866188 : Nat) + (3267298669 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4120866188 : Nat) + (3267298669 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4120866188 : Nat) + (3267298669 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4120866188 : Nat) + (3267298669 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([13, 37, 38, 57, 7, 11, 14, 62, 55, 35, 17, 52, 28, 32, 8] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 45, 47, 61, 15, 15, 15, 61, 61, 47, 25, 61, 12, 45, 12, 45, 0, 39, 61, 39, 47, 47, 61, 39, 39, 33, 36, 61, 36, 45, 47, 39, 0, 61, 39, 47, 46, 54, 54, 39, 54, 54, 60, 36, 46, 61, 61, 61, 0, 61, 59, 61, 61, 61, 59, 25, 61, 61, 56, 56, 15, 39, 39, 61, 0, 15, 15, 54, 39, 39, 21, 54, 22, 39, 15, 15, 47, 47, 59, 15, 0, 15, 59, 59, 43, 27, 61, 27, 43, 9, 15, 47, 46, 61, 15, 15, 0, 46, 54, 47, 27, 60, 12, 46, 12, 61, 61, 54, 61, 54, 59, 46, 0, 54, 59, 61, 60, 60, 60, 60, 61, 39, 54, 61, 39, 59, 54, 54, 0, 39, 21, 54, 61, 54, 61, 47, 39, 39, 59, 39, 43, 47, 59, 39, 0, 33, 54, 61, 33, 43, 25, 33, 54, 25, 21, 27, 27, 61, 21, 33, 0, 21, 25, 33, 25, 61, 36, 54, 61, 54, 61, 60, 60, 54, 54, 21, 0, 60, 36, 60, 12, 61, 60, 61, 22, 27, 12, 60, 61, 61, 25, 60, 0, 60, 12, 45, 36, 36, 56, 39, 43, 46, 60, 54, 33, 33, 36, 60, 0, 0, 12, 45, 46, 56, 15, 9, 12, 60, 61, 43, 25, 60, 12, 0, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
