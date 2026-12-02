import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6346 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2297750862 : Nat) + (616535595 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2297750862 : Nat) + (616535595 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2297750862 : Nat) + (616535595 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2297750862 : Nat) + (616535595 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([44, 8, 13, 47, 27, 41, 42, 61, 37, 32, 1, 14, 18, 51, 52, 23] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 40, 45, 46, 63, 45, 46, 60, 45, 40, 45, 46, 62, 63, 60, 63, 40, 0, 12, 46, 26, 40, 40, 60, 45, 40, 9, 12, 26, 59, 60, 30, 45, 12, 0, 45, 29, 45, 46, 45, 45, 45, 9, 12, 30, 63, 60, 29, 46, 46, 45, 0, 63, 45, 46, 63, 45, 46, 45, 46, 63, 63, 63, 63, 63, 26, 29, 63, 0, 59, 59, 63, 63, 59, 25, 30, 26, 59, 63, 19, 45, 40, 45, 45, 59, 0, 43, 57, 45, 40, 9, 46, 59, 59, 60, 63, 46, 40, 46, 46, 59, 43, 0, 63, 46, 40, 43, 46, 34, 59, 62, 63, 60, 60, 45, 63, 63, 57, 63, 0, 45, 60, 57, 63, 63, 63, 60, 63, 45, 45, 45, 45, 63, 45, 46, 45, 0, 36, 5, 46, 54, 39, 36, 39, 40, 40, 45, 46, 59, 40, 40, 60, 36, 0, 0, 46, 34, 34, 36, 54, 45, 9, 9, 45, 25, 9, 43, 57, 5, 0, 0, 12, 19, 19, 36, 19, 46, 12, 12, 46, 30, 46, 46, 63, 46, 46, 12, 0, 30, 63, 62, 30, 62, 26, 30, 63, 26, 59, 34, 63, 54, 34, 19, 30, 0, 19, 54, 19, 63, 59, 63, 63, 59, 59, 59, 63, 39, 34, 19, 63, 19, 0, 54, 19, 60, 60, 60, 63, 63, 60, 62, 60, 36, 36, 36, 62, 54, 54, 0, 54, 63, 30, 29, 63, 19, 63, 63, 63, 39, 54, 19, 30, 19, 19, 54, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
