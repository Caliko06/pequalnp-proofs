import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7054 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((926798995 : Nat) + (2758500580 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((926798995 : Nat) + (2758500580 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((926798995 : Nat) + (2758500580 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((926798995 : Nat) + (2758500580 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([1, 34, 54, 46, 10, 58, 15, 39, 63, 45, 48, 51, 18, 25, 21, 4] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 35, 55, 47, 11, 59, 13, 35, 59, 41, 33, 35, 17, 17, 17, 5, 35, 0, 50, 42, 42, 50, 47, 35, 62, 47, 50, 50, 50, 59, 55, 36, 55, 50, 0, 62, 62, 62, 62, 55, 62, 62, 52, 55, 50, 62, 55, 52, 47, 42, 62, 0, 42, 62, 47, 47, 62, 47, 62, 62, 62, 62, 62, 44, 11, 42, 62, 42, 0, 42, 11, 47, 62, 47, 56, 59, 2, 27, 31, 8, 59, 50, 62, 62, 42, 0, 62, 62, 62, 62, 56, 59, 50, 59, 62, 62, 13, 47, 62, 47, 11, 62, 0, 47, 47, 47, 62, 59, 31, 31, 31, 13, 35, 35, 55, 47, 47, 62, 47, 0, 55, 47, 55, 55, 55, 59, 55, 36, 59, 62, 62, 62, 62, 62, 47, 55, 0, 47, 62, 59, 62, 59, 55, 62, 41, 47, 62, 47, 47, 62, 47, 47, 47, 0, 60, 59, 62, 57, 13, 44, 33, 50, 52, 62, 56, 56, 62, 55, 62, 60, 0, 50, 50, 57, 52, 52, 35, 50, 55, 62, 59, 59, 59, 55, 59, 59, 50, 0, 50, 59, 55, 55, 17, 50, 50, 62, 2, 50, 31, 55, 62, 62, 50, 50, 0, 27, 23, 22, 17, 59, 62, 62, 27, 59, 31, 59, 59, 57, 57, 59, 27, 0, 17, 17, 17, 55, 55, 62, 31, 62, 31, 55, 55, 13, 52, 55, 23, 17, 0, 5, 5, 36, 52, 44, 8, 62, 13, 36, 62, 44, 52, 55, 22, 17, 5, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
