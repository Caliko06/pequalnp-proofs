import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7076 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2339219502 : Nat) + (2429132657 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2339219502 : Nat) + (2429132657 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2339219502 : Nat) + (2429132657 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2339219502 : Nat) + (2429132657 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([21, 1, 13, 37, 38, 22, 2, 51, 60, 32, 16, 25, 41, 11, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 17, 29, 53, 53, 23, 23, 53, 61, 53, 20, 29, 61, 29, 61, 17, 0, 9, 33, 39, 23, 0, 49, 61, 33, 17, 17, 33, 9, 61, 29, 9, 0, 45, 46, 30, 14, 61, 61, 45, 29, 29, 45, 9, 61, 53, 33, 45, 0, 39, 53, 39, 53, 61, 33, 53, 61, 45, 45, 61, 53, 39, 46, 39, 0, 6, 34, 50, 62, 34, 52, 62, 46, 46, 62, 23, 23, 30, 53, 6, 0, 6, 50, 62, 52, 20, 30, 62, 30, 62, 23, 0, 14, 39, 34, 6, 0, 50, 62, 34, 0, 26, 35, 10, 62, 53, 49, 61, 53, 50, 50, 50, 0, 62, 50, 50, 59, 59, 59, 59, 61, 61, 61, 61, 62, 62, 62, 62, 0, 56, 56, 61, 61, 62, 62, 53, 33, 45, 33, 34, 52, 34, 50, 56, 0, 0, 57, 33, 35, 62, 20, 17, 29, 53, 52, 20, 0, 50, 56, 0, 0, 17, 57, 26, 62, 29, 17, 29, 61, 62, 30, 26, 59, 61, 57, 17, 0, 57, 9, 61, 61, 33, 45, 45, 46, 62, 35, 59, 61, 33, 57, 57, 0, 9, 61, 29, 9, 9, 45, 46, 30, 10, 59, 62, 35, 26, 9, 9, 0, 59, 61, 61, 61, 61, 62, 62, 62, 59, 62, 62, 62, 61, 61, 59, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
