import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7160 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1094532999 : Nat) + (4152531987 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([7, 19, 21, 30, 55, 47, 36, 49, 61, 58, 1, 11, 2, 24, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 23, 23, 31, 39, 39, 39, 53, 53, 59, 5, 15, 6, 31, 15, 23, 0, 23, 31, 51, 59, 54, 51, 59, 59, 17, 27, 3, 27, 31, 23, 23, 0, 31, 53, 53, 53, 53, 53, 59, 17, 31, 23, 29, 29, 31, 31, 31, 0, 54, 46, 54, 59, 31, 26, 31, 31, 26, 28, 28, 39, 51, 53, 54, 0, 39, 54, 53, 53, 59, 53, 59, 54, 59, 54, 39, 59, 53, 46, 39, 0, 46, 59, 45, 59, 45, 15, 46, 59, 46, 39, 54, 53, 54, 54, 46, 0, 53, 53, 54, 37, 46, 38, 52, 4, 53, 51, 53, 59, 53, 59, 53, 0, 53, 59, 17, 59, 51, 48, 53, 53, 59, 53, 31, 53, 45, 53, 53, 0, 59, 53, 59, 59, 29, 45, 59, 59, 59, 26, 59, 59, 54, 59, 59, 0, 59, 59, 50, 26, 46, 5, 17, 17, 31, 53, 45, 37, 17, 53, 59, 0, 3, 3, 25, 5, 15, 27, 31, 31, 59, 15, 46, 59, 59, 59, 3, 0, 3, 27, 15, 6, 3, 23, 26, 54, 46, 38, 51, 59, 50, 3, 3, 0, 26, 14, 31, 27, 29, 28, 59, 59, 52, 48, 29, 26, 25, 27, 26, 0, 28, 15, 31, 29, 28, 54, 46, 4, 53, 45, 46, 5, 15, 14, 28, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
