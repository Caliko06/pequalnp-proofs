import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7148 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((296702746 : Nat) + (1050386420 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((296702746 : Nat) + (1050386420 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((296702746 : Nat) + (1050386420 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((296702746 : Nat) + (1050386420 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([14, 4, 34, 37, 47, 58, 52, 61, 28, 40, 1, 18, 49, 21, 55] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 6, 46, 46, 46, 62, 62, 63, 30, 46, 15, 30, 63, 31, 63, 6, 0, 32, 5, 46, 62, 20, 53, 20, 32, 5, 22, 53, 20, 54, 46, 32, 0, 35, 46, 50, 54, 63, 62, 32, 35, 50, 50, 54, 54, 46, 5, 35, 0, 45, 63, 53, 53, 53, 45, 33, 54, 53, 53, 53, 46, 46, 46, 45, 0, 63, 63, 63, 63, 46, 45, 63, 63, 63, 63, 62, 62, 50, 63, 63, 0, 62, 63, 62, 56, 56, 50, 56, 63, 63, 62, 20, 54, 53, 63, 62, 0, 53, 20, 56, 53, 54, 53, 53, 54, 63, 53, 63, 53, 63, 63, 53, 0, 29, 56, 53, 63, 53, 53, 63, 30, 20, 62, 53, 63, 62, 20, 29, 0, 56, 29, 30, 56, 29, 63, 46, 32, 32, 45, 46, 56, 56, 56, 56, 0, 33, 56, 56, 56, 63, 15, 5, 35, 33, 45, 56, 53, 53, 29, 33, 0, 2, 33, 5, 53, 30, 22, 50, 54, 63, 50, 54, 63, 30, 56, 2, 0, 50, 22, 54, 63, 53, 50, 53, 63, 56, 53, 53, 56, 56, 33, 50, 0, 53, 53, 31, 20, 54, 53, 63, 63, 53, 53, 29, 56, 5, 22, 53, 0, 53, 63, 54, 54, 53, 63, 63, 54, 63, 63, 63, 53, 54, 53, 53, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
