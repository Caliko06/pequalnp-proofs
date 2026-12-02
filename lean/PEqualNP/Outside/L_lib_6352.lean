import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6352 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3352705412 : Nat) + (2138104454 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3352705412 : Nat) + (2138104454 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3352705412 : Nat) + (2138104454 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3352705412 : Nat) + (2138104454 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([11, 17, 33, 34, 7, 8, 13, 47, 31, 18, 20, 53, 62, 57] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 27, 43, 43, 15, 10, 15, 43, 27, 27, 29, 63, 63, 43, 27, 0, 49, 51, 21, 16, 29, 63, 29, 19, 21, 49, 63, 49, 43, 49, 0, 35, 37, 40, 37, 43, 63, 51, 49, 49, 63, 49, 43, 51, 35, 0, 38, 42, 44, 43, 63, 50, 50, 55, 50, 51, 15, 21, 37, 38, 0, 15, 15, 15, 15, 19, 21, 55, 63, 63, 10, 16, 40, 42, 15, 0, 9, 44, 29, 16, 28, 49, 44, 40, 15, 29, 37, 44, 15, 9, 0, 15, 29, 29, 29, 37, 63, 29, 43, 63, 43, 43, 15, 44, 15, 0, 63, 63, 63, 63, 63, 63, 27, 29, 63, 63, 15, 29, 29, 63, 0, 27, 29, 63, 63, 63, 27, 19, 51, 50, 19, 16, 29, 63, 27, 0, 16, 55, 50, 51, 29, 21, 49, 50, 21, 28, 29, 63, 29, 16, 0, 21, 28, 49, 63, 49, 49, 55, 55, 49, 37, 63, 63, 55, 21, 0, 63, 49, 63, 63, 63, 50, 63, 44, 63, 63, 63, 50, 28, 63, 0, 63, 43, 49, 49, 51, 63, 40, 29, 63, 63, 51, 49, 49, 63, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
