import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6750 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2448817536 : Nat) + (3397277334 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2448817536 : Nat) + (3397277334 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2448817536 : Nat) + (3397277334 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2448817536 : Nat) + (3397277334 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([39, 34, 36, 11, 13, 46, 8, 63, 51, 33, 53, 23, 16, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 38, 38, 47, 47, 47, 47, 55, 55, 37, 55, 55, 55, 55, 38, 0, 38, 43, 47, 38, 40, 58, 35, 35, 55, 55, 48, 38, 38, 38, 0, 47, 45, 38, 40, 61, 55, 37, 37, 55, 48, 38, 47, 43, 47, 0, 9, 47, 9, 47, 43, 43, 61, 27, 27, 58, 47, 47, 45, 9, 0, 47, 9, 61, 61, 45, 61, 29, 29, 61, 47, 38, 38, 47, 47, 0, 40, 47, 58, 47, 61, 55, 60, 38, 47, 40, 40, 9, 9, 40, 0, 61, 58, 40, 61, 30, 0, 60, 55, 58, 61, 47, 61, 47, 61, 0, 55, 61, 61, 55, 61, 55, 55, 35, 55, 43, 61, 58, 58, 55, 0, 35, 55, 55, 48, 55, 37, 35, 37, 43, 45, 47, 40, 61, 35, 0, 37, 55, 48, 55, 55, 55, 37, 61, 61, 61, 61, 61, 55, 37, 0, 55, 48, 55, 55, 55, 55, 27, 29, 55, 30, 55, 55, 55, 55, 0, 19, 55, 55, 48, 48, 27, 29, 60, 0, 61, 48, 48, 48, 19, 0, 48, 55, 38, 38, 58, 61, 38, 60, 55, 55, 55, 55, 55, 48, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
