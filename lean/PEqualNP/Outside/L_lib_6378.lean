import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6378 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2357947550 : Nat) + (4034444029 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2357947550 : Nat) + (4034444029 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2357947550 : Nat) + (4034444029 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2357947550 : Nat) + (4034444029 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([4, 13, 14, 16, 1, 51, 2, 26, 32, 41, 39, 23, 54, 63, 44] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 12, 12, 20, 5, 55, 6, 30, 0, 40, 6, 22, 22, 55, 12, 12, 0, 15, 29, 9, 59, 15, 30, 40, 9, 15, 29, 55, 29, 12, 12, 15, 0, 30, 15, 59, 6, 30, 46, 46, 46, 30, 46, 46, 46, 20, 29, 30, 0, 0, 50, 18, 24, 48, 57, 55, 22, 50, 59, 56, 5, 9, 15, 0, 0, 49, 0, 25, 33, 33, 33, 21, 55, 59, 40, 55, 59, 59, 50, 49, 0, 50, 59, 50, 59, 55, 55, 55, 59, 59, 6, 15, 6, 18, 0, 50, 0, 18, 0, 42, 6, 22, 50, 59, 46, 30, 30, 30, 24, 25, 59, 18, 0, 58, 59, 59, 30, 58, 59, 58, 0, 40, 46, 48, 33, 50, 0, 58, 0, 40, 33, 55, 50, 59, 40, 40, 9, 46, 57, 33, 59, 42, 59, 40, 0, 33, 59, 59, 59, 40, 6, 15, 46, 55, 33, 55, 6, 59, 33, 33, 0, 55, 55, 55, 46, 22, 29, 30, 22, 21, 55, 22, 30, 55, 59, 55, 0, 55, 55, 55, 22, 55, 46, 50, 55, 55, 50, 58, 50, 59, 55, 55, 0, 55, 46, 55, 29, 46, 59, 59, 59, 59, 59, 59, 59, 55, 55, 55, 0, 46, 12, 12, 46, 56, 40, 59, 46, 58, 40, 40, 46, 55, 46, 46, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
