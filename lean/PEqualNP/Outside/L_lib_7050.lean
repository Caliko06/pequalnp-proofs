import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7050 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4064997007 : Nat) + (1284890960 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4064997007 : Nat) + (1284890960 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4064997007 : Nat) + (1284890960 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4064997007 : Nat) + (1284890960 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([40, 55, 22, 59, 50, 52, 38, 62, 28, 0, 19, 7, 10, 9, 45] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 60, 57, 56, 60, 44, 60, 60, 32, 57, 44, 42, 41, 44, 63, 0, 54, 63, 54, 54, 54, 63, 63, 54, 51, 39, 63, 63, 63, 60, 54, 0, 63, 54, 54, 54, 54, 20, 20, 23, 23, 26, 27, 63, 57, 63, 63, 0, 51, 63, 63, 63, 63, 57, 51, 63, 43, 57, 63, 56, 54, 54, 51, 0, 54, 54, 54, 60, 34, 51, 54, 42, 57, 63, 60, 54, 54, 63, 54, 0, 54, 60, 60, 32, 54, 54, 60, 61, 61, 44, 54, 54, 63, 54, 54, 0, 54, 60, 34, 54, 39, 42, 44, 44, 60, 63, 54, 63, 54, 60, 54, 0, 60, 60, 63, 63, 42, 63, 63, 60, 63, 20, 63, 60, 60, 60, 60, 0, 24, 27, 23, 26, 24, 61, 32, 54, 20, 57, 34, 32, 34, 60, 24, 0, 18, 6, 8, 8, 44, 57, 51, 23, 51, 51, 54, 54, 63, 27, 18, 0, 23, 27, 27, 63, 44, 39, 23, 63, 54, 54, 39, 63, 23, 6, 23, 0, 6, 5, 39, 42, 63, 26, 43, 42, 60, 42, 42, 26, 8, 27, 6, 0, 8, 44, 41, 63, 27, 57, 57, 61, 44, 63, 24, 8, 27, 5, 8, 0, 41, 44, 63, 63, 63, 63, 61, 44, 63, 61, 44, 63, 39, 44, 41, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
