import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7282 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3185898602 : Nat) + (856926193 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3185898602 : Nat) + (856926193 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3185898602 : Nat) + (856926193 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3185898602 : Nat) + (856926193 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([3, 18, 27, 6, 10, 23, 5, 39, 15, 49, 40, 52, 24, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 19, 19, 7, 11, 19, 7, 35, 11, 51, 43, 55, 25, 63, 19, 0, 19, 2, 2, 19, 20, 55, 30, 51, 58, 54, 16, 63, 19, 19, 0, 30, 11, 19, 25, 63, 11, 59, 59, 63, 25, 63, 7, 2, 30, 0, 2, 7, 7, 7, 7, 55, 46, 54, 30, 63, 11, 2, 11, 2, 0, 30, 11, 46, 11, 59, 8, 62, 8, 63, 19, 19, 19, 7, 30, 0, 7, 55, 7, 55, 63, 55, 30, 63, 7, 20, 25, 7, 11, 7, 0, 7, 7, 53, 44, 53, 25, 53, 35, 55, 63, 7, 46, 55, 7, 0, 7, 55, 46, 55, 63, 63, 11, 30, 11, 7, 11, 7, 7, 7, 0, 63, 46, 63, 30, 63, 51, 51, 59, 55, 59, 55, 53, 55, 63, 0, 33, 53, 25, 53, 43, 58, 59, 46, 8, 63, 44, 46, 46, 33, 0, 44, 8, 44, 55, 54, 63, 54, 62, 55, 53, 55, 63, 53, 44, 0, 20, 53, 25, 16, 25, 30, 8, 30, 25, 63, 30, 25, 8, 20, 0, 25, 63, 63, 63, 63, 63, 63, 53, 63, 63, 53, 44, 53, 25, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
