import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7312 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2144543564 : Nat) + (1703612203 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2144543564 : Nat) + (1703612203 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2144543564 : Nat) + (1703612203 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2144543564 : Nat) + (1703612203 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([37, 61, 3, 6, 23, 51, 13, 27, 17, 20, 62, 32, 8, 42] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 53, 39, 39, 53, 53, 45, 63, 53, 53, 63, 36, 45, 47, 53, 0, 63, 63, 63, 63, 45, 63, 57, 60, 63, 60, 60, 63, 39, 63, 0, 7, 19, 19, 15, 19, 19, 21, 63, 34, 11, 34, 39, 63, 7, 0, 7, 54, 15, 31, 21, 4, 54, 38, 14, 46, 53, 63, 19, 7, 0, 19, 31, 31, 21, 21, 63, 54, 31, 63, 53, 63, 19, 54, 19, 0, 63, 59, 19, 54, 63, 50, 59, 59, 45, 45, 15, 15, 31, 63, 0, 31, 21, 21, 63, 45, 12, 47, 63, 63, 19, 31, 31, 59, 31, 0, 19, 31, 63, 59, 11, 59, 53, 57, 19, 21, 21, 19, 21, 19, 0, 21, 63, 1, 1, 59, 53, 60, 21, 4, 21, 54, 21, 31, 21, 0, 60, 52, 12, 60, 63, 63, 63, 54, 63, 63, 63, 63, 63, 60, 0, 60, 60, 46, 36, 60, 34, 38, 54, 50, 45, 59, 1, 52, 60, 0, 0, 34, 45, 60, 11, 14, 31, 59, 12, 11, 1, 12, 60, 0, 0, 10, 47, 63, 34, 46, 63, 59, 47, 59, 59, 60, 46, 34, 10, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
