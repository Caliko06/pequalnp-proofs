import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6498 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2546907480 : Nat) + (1003159265 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2546907480 : Nat) + (1003159265 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2546907480 : Nat) + (1003159265 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2546907480 : Nat) + (1003159265 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([32, 3, 4, 8, 26, 31, 13, 37, 42, 38, 41, 60, 51, 25] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 35, 36, 40, 58, 63, 40, 36, 40, 36, 40, 52, 50, 48, 35, 0, 7, 10, 27, 27, 9, 35, 35, 35, 35, 63, 35, 27, 36, 7, 0, 0, 30, 30, 5, 36, 40, 36, 40, 52, 53, 29, 40, 10, 0, 0, 10, 30, 9, 40, 40, 40, 40, 40, 58, 9, 58, 27, 30, 10, 0, 30, 30, 63, 58, 62, 58, 62, 58, 27, 63, 27, 30, 30, 30, 0, 29, 63, 63, 63, 63, 63, 63, 29, 40, 9, 5, 9, 30, 29, 0, 5, 40, 36, 9, 29, 63, 29, 36, 35, 36, 40, 63, 63, 5, 0, 40, 36, 33, 53, 53, 53, 40, 35, 40, 40, 58, 63, 40, 40, 0, 34, 40, 62, 58, 58, 36, 35, 36, 40, 62, 63, 36, 36, 34, 0, 40, 62, 50, 63, 40, 35, 40, 40, 58, 63, 9, 33, 40, 40, 0, 40, 35, 9, 52, 63, 52, 40, 62, 63, 29, 53, 62, 62, 40, 0, 63, 29, 50, 35, 53, 58, 58, 63, 63, 53, 58, 50, 35, 63, 0, 27, 48, 27, 29, 9, 27, 29, 29, 53, 58, 63, 9, 29, 27, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
