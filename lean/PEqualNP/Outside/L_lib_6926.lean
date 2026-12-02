import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6926 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((415615468 : Nat) + (996966123 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((415615468 : Nat) + (996966123 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((415615468 : Nat) + (996966123 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((415615468 : Nat) + (996966123 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([8, 16, 28, 32, 42, 27, 44, 53, 56, 41, 51, 5, 23, 2, 54, 14] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 24, 24, 40, 40, 26, 40, 52, 40, 40, 58, 13, 31, 10, 62, 12, 24, 0, 24, 48, 58, 26, 52, 52, 48, 49, 49, 21, 21, 0, 52, 30, 24, 24, 0, 52, 62, 31, 12, 52, 24, 40, 63, 29, 31, 30, 62, 30, 40, 48, 52, 0, 40, 58, 40, 52, 48, 40, 49, 36, 55, 34, 52, 40, 40, 58, 62, 40, 0, 58, 40, 63, 58, 40, 58, 47, 63, 34, 62, 10, 26, 26, 31, 58, 58, 0, 63, 63, 58, 25, 19, 31, 31, 26, 63, 31, 40, 52, 12, 40, 40, 63, 0, 52, 40, 40, 63, 36, 63, 40, 62, 12, 52, 52, 52, 52, 63, 63, 52, 0, 52, 49, 55, 21, 55, 55, 55, 63, 40, 48, 24, 48, 58, 58, 40, 52, 0, 40, 58, 52, 63, 58, 62, 62, 40, 49, 40, 40, 40, 25, 40, 49, 40, 0, 49, 13, 63, 40, 63, 47, 58, 49, 63, 49, 58, 19, 63, 55, 58, 49, 0, 55, 55, 34, 55, 63, 13, 21, 29, 36, 47, 31, 36, 21, 52, 13, 55, 0, 21, 4, 55, 13, 31, 21, 31, 55, 63, 31, 63, 55, 63, 63, 55, 21, 0, 19, 55, 31, 10, 0, 30, 34, 34, 26, 40, 55, 58, 40, 34, 4, 19, 0, 34, 10, 62, 52, 62, 52, 62, 63, 62, 55, 62, 63, 55, 55, 55, 34, 0, 62, 12, 30, 30, 40, 10, 31, 12, 63, 62, 47, 63, 13, 31, 10, 62, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
