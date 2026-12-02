import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6734 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3921096321 : Nat) + (3620918055 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3921096321 : Nat) + (3620918055 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3921096321 : Nat) + (3620918055 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3921096321 : Nat) + (3620918055 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 18 (fun j i => Nat.testBit (([7, 10, 18, 0, 34, 24, 27, 37, 9, 29, 17, 57, 30, 47, 44, 58, 52, 55] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 22, 6, 39, 28, 19, 39, 15, 15, 19, 61, 22, 39, 45, 59, 53, 39, 15, 0, 26, 8, 42, 26, 26, 45, 8, 28, 26, 59, 26, 43, 42, 42, 50, 59, 22, 26, 0, 2, 50, 26, 26, 53, 26, 28, 19, 59, 26, 59, 50, 50, 50, 51, 6, 8, 2, 0, 2, 8, 26, 36, 8, 28, 1, 48, 28, 45, 36, 50, 48, 53, 39, 42, 50, 2, 0, 50, 59, 39, 43, 61, 51, 59, 50, 43, 42, 50, 50, 51, 28, 26, 26, 8, 50, 0, 26, 61, 25, 28, 25, 25, 28, 61, 28, 26, 48, 61, 19, 26, 26, 26, 59, 26, 0, 61, 25, 25, 25, 59, 26, 59, 61, 59, 61, 59, 39, 45, 53, 36, 39, 61, 61, 0, 45, 61, 53, 61, 61, 45, 45, 61, 53, 53, 15, 8, 26, 8, 43, 25, 25, 45, 0, 25, 25, 25, 28, 45, 45, 59, 61, 61, 15, 28, 28, 28, 61, 28, 25, 61, 25, 0, 25, 61, 28, 61, 61, 61, 61, 61, 19, 26, 19, 1, 51, 25, 25, 53, 25, 25, 0, 25, 28, 61, 61, 59, 53, 53, 61, 59, 59, 48, 59, 25, 59, 61, 25, 61, 25, 0, 61, 61, 61, 59, 61, 61, 22, 26, 26, 28, 50, 28, 26, 61, 28, 28, 28, 61, 0, 15, 28, 26, 28, 22, 39, 43, 59, 45, 43, 61, 59, 45, 45, 61, 61, 61, 15, 0, 45, 59, 61, 39, 45, 42, 50, 36, 42, 28, 61, 45, 45, 61, 61, 61, 28, 45, 0, 42, 36, 61, 59, 42, 50, 50, 50, 26, 59, 61, 59, 61, 59, 59, 26, 59, 42, 0, 50, 59, 53, 50, 50, 48, 50, 48, 61, 53, 61, 61, 53, 61, 28, 61, 36, 50, 0, 53, 39, 59, 51, 53, 51, 61, 59, 53, 61, 61, 53, 61, 22, 39, 61, 59, 53, 0] : List Nat).getD (j.val * 18 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
