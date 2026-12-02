import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6358 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3986285180 : Nat) + (2528600775 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3986285180 : Nat) + (2528600775 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3986285180 : Nat) + (2528600775 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3986285180 : Nat) + (2528600775 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([60, 5, 9, 20, 24, 58, 29, 39, 53, 57, 32, 2, 46, 30, 19, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 61, 61, 28, 56, 62, 61, 62, 61, 61, 56, 62, 62, 62, 62, 62, 61, 0, 1, 21, 28, 62, 21, 37, 37, 61, 37, 7, 47, 28, 21, 61, 61, 1, 0, 28, 25, 59, 25, 47, 61, 25, 40, 11, 47, 28, 25, 61, 28, 21, 28, 0, 28, 62, 28, 54, 21, 61, 36, 22, 62, 28, 22, 62, 56, 28, 25, 28, 0, 56, 28, 62, 61, 56, 56, 18, 62, 28, 25, 62, 62, 62, 59, 62, 56, 0, 62, 62, 62, 59, 56, 42, 62, 62, 59, 62, 61, 21, 25, 28, 28, 62, 0, 61, 61, 61, 61, 28, 62, 28, 25, 61, 62, 37, 47, 54, 62, 62, 61, 0, 37, 61, 37, 35, 47, 62, 51, 47, 61, 37, 61, 21, 61, 62, 61, 37, 0, 61, 37, 54, 62, 62, 51, 61, 61, 61, 25, 61, 56, 59, 61, 61, 61, 0, 56, 59, 62, 62, 59, 61, 56, 37, 40, 36, 56, 56, 61, 37, 37, 56, 0, 0, 44, 62, 51, 62, 62, 7, 11, 22, 18, 42, 28, 35, 54, 59, 0, 0, 42, 22, 18, 62, 62, 47, 47, 62, 62, 62, 62, 47, 62, 62, 44, 42, 0, 62, 62, 62, 62, 28, 28, 28, 28, 62, 28, 62, 62, 62, 62, 22, 62, 0, 22, 62, 62, 21, 25, 22, 25, 59, 25, 51, 51, 59, 51, 18, 62, 22, 0, 59, 62, 61, 61, 62, 62, 62, 61, 47, 61, 61, 62, 62, 62, 62, 59, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
