import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6470 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3497570101 : Nat) + (4180009467 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3497570101 : Nat) + (4180009467 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3497570101 : Nat) + (4180009467 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3497570101 : Nat) + (4180009467 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([19, 50, 59, 2, 40, 9, 22, 60, 31, 46, 35, 36, 21, 45] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 51, 51, 18, 58, 27, 23, 58, 27, 58, 51, 55, 23, 57, 51, 0, 58, 34, 58, 58, 54, 58, 58, 58, 51, 54, 55, 58, 51, 58, 0, 58, 58, 57, 58, 58, 27, 58, 51, 58, 57, 57, 18, 34, 58, 0, 42, 3, 18, 58, 27, 42, 34, 34, 23, 44, 58, 58, 58, 42, 0, 41, 58, 44, 58, 44, 43, 44, 57, 44, 27, 58, 57, 3, 41, 0, 29, 57, 29, 44, 43, 44, 29, 41, 23, 54, 58, 18, 58, 29, 0, 54, 23, 54, 55, 54, 23, 55, 58, 58, 58, 58, 44, 57, 54, 0, 29, 44, 58, 52, 52, 44, 27, 58, 27, 27, 58, 29, 23, 29, 0, 14, 55, 55, 29, 29, 58, 58, 58, 42, 44, 44, 54, 44, 14, 0, 43, 44, 55, 44, 51, 51, 51, 34, 43, 43, 55, 58, 55, 43, 0, 34, 55, 43, 55, 54, 58, 34, 44, 44, 54, 52, 55, 44, 34, 0, 52, 44, 23, 55, 57, 23, 57, 29, 23, 52, 29, 55, 55, 52, 0, 29, 57, 58, 57, 44, 44, 41, 55, 44, 29, 44, 43, 44, 29, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
