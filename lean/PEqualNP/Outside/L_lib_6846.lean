import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6846 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1441250909 : Nat) + (909837600 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1441250909 : Nat) + (909837600 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1441250909 : Nat) + (909837600 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1441250909 : Nat) + (909837600 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([37, 40, 51, 57, 21, 48, 60, 58, 3, 9, 12, 0, 24, 22] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 45, 55, 45, 5, 36, 45, 63, 39, 45, 45, 36, 56, 55, 45, 0, 59, 56, 56, 56, 56, 56, 43, 41, 44, 32, 56, 62, 55, 59, 0, 59, 55, 50, 63, 59, 35, 59, 63, 50, 59, 55, 45, 56, 59, 0, 29, 56, 56, 59, 59, 41, 56, 56, 56, 63, 5, 56, 55, 29, 0, 20, 29, 63, 19, 29, 29, 20, 29, 20, 36, 56, 50, 56, 20, 0, 56, 56, 50, 56, 56, 32, 56, 54, 45, 56, 63, 56, 29, 56, 0, 62, 63, 56, 44, 56, 56, 62, 63, 56, 59, 59, 63, 56, 62, 0, 59, 59, 62, 56, 56, 62, 39, 43, 35, 59, 19, 50, 63, 59, 0, 1, 14, 1, 27, 19, 45, 41, 59, 41, 29, 56, 56, 59, 1, 0, 8, 8, 25, 31, 45, 44, 63, 56, 29, 56, 44, 62, 14, 8, 0, 8, 8, 20, 36, 32, 50, 56, 20, 32, 56, 56, 1, 8, 8, 0, 8, 20, 56, 56, 59, 56, 29, 56, 56, 56, 27, 25, 8, 8, 0, 20, 55, 62, 55, 63, 20, 54, 62, 62, 19, 31, 20, 20, 20, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
