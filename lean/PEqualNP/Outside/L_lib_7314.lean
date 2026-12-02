import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7314 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2792324703 : Nat) + (2131349562 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2792324703 : Nat) + (2131349562 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2792324703 : Nat) + (2131349562 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2792324703 : Nat) + (2131349562 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([31, 47, 21, 13, 37, 48, 61, 59, 62, 35, 11, 26, 22, 0, 14] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 23, 15, 63, 63, 63, 63, 63, 63, 27, 30, 30, 30, 30, 63, 0, 63, 45, 45, 63, 63, 63, 63, 43, 43, 63, 63, 45, 15, 23, 63, 0, 5, 53, 53, 53, 63, 63, 55, 27, 30, 23, 20, 30, 15, 45, 5, 0, 45, 53, 45, 63, 63, 45, 15, 30, 30, 8, 15, 63, 45, 53, 45, 0, 53, 53, 63, 63, 39, 45, 63, 55, 32, 45, 63, 63, 53, 53, 53, 0, 53, 50, 54, 50, 50, 50, 54, 32, 54, 63, 63, 53, 45, 53, 53, 0, 63, 63, 63, 63, 63, 63, 53, 63, 63, 63, 63, 63, 63, 50, 63, 0, 63, 43, 43, 27, 63, 50, 63, 63, 63, 63, 63, 63, 54, 63, 63, 0, 63, 63, 30, 54, 54, 30, 63, 43, 55, 45, 39, 50, 63, 43, 63, 0, 43, 50, 55, 34, 43, 27, 43, 27, 15, 45, 50, 63, 43, 63, 43, 0, 27, 30, 8, 15, 30, 63, 30, 30, 63, 50, 63, 27, 30, 50, 27, 0, 30, 24, 30, 30, 63, 23, 30, 55, 54, 63, 63, 54, 55, 30, 30, 0, 20, 30, 30, 45, 20, 8, 32, 32, 53, 50, 54, 34, 8, 24, 20, 0, 8, 30, 15, 30, 15, 45, 54, 63, 63, 30, 43, 15, 30, 30, 8, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
