import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6992 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2241457100 : Nat) + (3157351838 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2241457100 : Nat) + (3157351838 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2241457100 : Nat) + (3157351838 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2241457100 : Nat) + (3157351838 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([33, 26, 8, 13, 39, 19, 31, 6, 34, 59, 46, 36, 53, 16] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 41, 45, 37, 51, 57, 38, 32, 57, 47, 37, 49, 49, 57, 0, 10, 30, 62, 27, 30, 30, 50, 27, 62, 62, 62, 18, 41, 10, 0, 12, 47, 27, 30, 12, 32, 57, 12, 32, 57, 0, 45, 30, 12, 0, 47, 29, 29, 12, 47, 57, 47, 45, 45, 29, 37, 62, 47, 47, 0, 55, 55, 38, 38, 55, 47, 38, 55, 55, 51, 27, 27, 29, 55, 0, 27, 22, 51, 51, 62, 55, 55, 18, 57, 30, 30, 29, 55, 27, 0, 30, 62, 27, 62, 62, 55, 30, 38, 30, 12, 12, 38, 22, 30, 0, 38, 62, 38, 38, 55, 22, 32, 50, 32, 47, 38, 51, 62, 38, 0, 51, 38, 38, 55, 50, 57, 27, 57, 57, 55, 51, 27, 62, 51, 0, 62, 62, 57, 57, 47, 62, 12, 47, 47, 62, 62, 38, 38, 62, 0, 38, 62, 62, 37, 62, 32, 45, 38, 55, 62, 38, 38, 62, 38, 0, 37, 32, 49, 62, 57, 45, 55, 55, 55, 55, 55, 57, 62, 37, 0, 49, 49, 18, 0, 29, 55, 18, 30, 22, 50, 57, 62, 32, 49, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
