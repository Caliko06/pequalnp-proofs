import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7182 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2602820999 : Nat) + (3712302551 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2602820999 : Nat) + (3712302551 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2602820999 : Nat) + (3712302551 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2602820999 : Nat) + (3712302551 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([21, 7, 13, 14, 25, 28, 31, 43, 62, 1, 38, 44, 2, 48] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 23, 29, 30, 29, 29, 29, 61, 61, 5, 55, 61, 23, 53, 23, 0, 5, 6, 29, 30, 23, 47, 55, 5, 6, 47, 6, 55, 29, 5, 0, 12, 29, 29, 29, 47, 61, 9, 47, 12, 12, 61, 30, 6, 12, 0, 30, 30, 30, 47, 46, 12, 46, 46, 6, 52, 29, 29, 29, 30, 0, 29, 29, 57, 61, 9, 61, 61, 26, 57, 29, 30, 29, 30, 29, 0, 30, 61, 30, 29, 52, 12, 30, 52, 29, 23, 29, 30, 29, 30, 0, 47, 30, 29, 55, 61, 30, 61, 61, 47, 47, 47, 57, 61, 47, 0, 47, 41, 47, 47, 35, 57, 61, 55, 61, 46, 61, 30, 30, 47, 0, 61, 46, 46, 46, 52, 5, 5, 9, 12, 9, 29, 29, 41, 61, 0, 37, 41, 3, 49, 55, 6, 47, 46, 61, 52, 55, 47, 46, 37, 0, 46, 6, 52, 61, 47, 12, 46, 61, 12, 61, 47, 46, 41, 46, 0, 46, 52, 23, 6, 12, 6, 26, 30, 30, 35, 46, 3, 6, 46, 0, 18, 53, 55, 61, 52, 57, 52, 61, 57, 52, 49, 52, 52, 18, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
