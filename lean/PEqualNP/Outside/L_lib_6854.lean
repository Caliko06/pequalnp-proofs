import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6854 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2484069948 : Nat) + (3570006420 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2484069948 : Nat) + (3570006420 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2484069948 : Nat) + (3570006420 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2484069948 : Nat) + (3570006420 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([9, 5, 28, 34, 36, 40, 43, 48, 3, 17, 51, 39, 54, 58, 10, 31, 45] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 1, 29, 42, 41, 41, 41, 57, 11, 25, 59, 41, 61, 59, 11, 29, 41, 1, 0, 29, 38, 37, 41, 41, 53, 7, 21, 53, 37, 53, 61, 12, 29, 37, 29, 29, 0, 56, 52, 56, 61, 56, 30, 29, 61, 61, 52, 56, 30, 30, 61, 42, 38, 56, 0, 38, 42, 42, 50, 35, 50, 50, 38, 50, 50, 42, 59, 42, 41, 37, 52, 38, 0, 32, 42, 52, 38, 53, 53, 38, 52, 56, 42, 61, 37, 41, 41, 56, 42, 32, 0, 42, 56, 42, 57, 59, 42, 56, 56, 42, 61, 41, 41, 41, 61, 42, 42, 42, 0, 59, 35, 59, 59, 35, 59, 59, 42, 59, 41, 57, 53, 56, 50, 52, 56, 59, 0, 50, 49, 50, 53, 52, 56, 56, 61, 61, 11, 7, 30, 35, 38, 42, 35, 50, 0, 1, 35, 35, 50, 59, 11, 27, 41, 25, 21, 29, 50, 53, 57, 59, 49, 1, 0, 49, 53, 53, 59, 27, 29, 61, 59, 53, 61, 50, 53, 59, 59, 50, 35, 49, 0, 35, 50, 59, 59, 59, 61, 41, 37, 61, 38, 38, 42, 35, 53, 35, 53, 35, 0, 38, 59, 42, 23, 37, 61, 53, 52, 50, 52, 56, 59, 52, 50, 53, 50, 38, 0, 50, 50, 30, 61, 59, 61, 56, 50, 56, 56, 59, 56, 59, 59, 59, 59, 50, 0, 42, 59, 61, 11, 12, 30, 42, 42, 42, 42, 56, 11, 27, 59, 42, 50, 42, 0, 30, 42, 29, 29, 30, 59, 61, 61, 59, 61, 27, 29, 59, 23, 30, 59, 30, 0, 61, 41, 37, 61, 42, 37, 41, 41, 61, 41, 61, 61, 37, 61, 61, 42, 61, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
