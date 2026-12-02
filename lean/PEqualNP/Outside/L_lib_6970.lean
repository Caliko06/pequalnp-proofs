import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6970 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3516745653 : Nat) + (4054390907 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3516745653 : Nat) + (4054390907 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3516745653 : Nat) + (4054390907 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3516745653 : Nat) + (4054390907 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([9, 38, 43, 44, 7, 14, 33, 51, 31, 53, 2, 4, 48, 28] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 47, 41, 45, 15, 15, 41, 59, 29, 57, 11, 13, 57, 29, 47, 0, 47, 46, 39, 46, 39, 54, 54, 54, 34, 6, 54, 54, 41, 47, 0, 47, 47, 47, 41, 59, 59, 59, 42, 47, 59, 59, 45, 46, 47, 0, 47, 46, 45, 59, 47, 52, 46, 12, 52, 12, 15, 39, 47, 47, 0, 15, 39, 39, 15, 39, 6, 6, 54, 29, 15, 46, 47, 46, 15, 0, 47, 59, 15, 54, 6, 12, 58, 12, 41, 39, 41, 45, 39, 47, 0, 49, 59, 49, 34, 1, 49, 57, 59, 54, 59, 59, 39, 59, 49, 0, 59, 49, 50, 54, 50, 59, 29, 54, 59, 47, 15, 15, 59, 59, 0, 29, 27, 29, 59, 29, 57, 54, 59, 52, 39, 54, 49, 49, 29, 0, 54, 52, 52, 52, 11, 34, 42, 46, 6, 6, 34, 50, 27, 54, 0, 6, 50, 26, 13, 6, 47, 12, 6, 12, 1, 54, 29, 52, 6, 0, 52, 12, 57, 54, 59, 52, 54, 58, 49, 50, 59, 52, 50, 52, 0, 52, 29, 54, 59, 12, 29, 12, 57, 59, 29, 52, 26, 12, 52, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
