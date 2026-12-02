import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6744 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3600644895 : Nat) + (3997541228 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3600644895 : Nat) + (3997541228 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3600644895 : Nat) + (3997541228 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3600644895 : Nat) + (3997541228 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([37, 47, 31, 14, 59, 25, 13, 40, 11, 35, 19, 26, 38, 48, 0] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 39, 55, 46, 55, 53, 5, 44, 43, 39, 55, 60, 39, 53, 36, 39, 0, 15, 46, 43, 43, 15, 46, 43, 43, 55, 46, 46, 60, 46, 55, 15, 0, 15, 27, 29, 29, 60, 27, 55, 27, 27, 55, 60, 29, 46, 46, 15, 0, 46, 29, 15, 46, 15, 46, 27, 10, 46, 60, 10, 55, 43, 27, 46, 0, 27, 43, 56, 43, 51, 51, 27, 55, 56, 56, 53, 43, 29, 29, 27, 0, 29, 56, 27, 51, 27, 27, 60, 56, 24, 5, 15, 29, 15, 43, 29, 0, 44, 15, 43, 29, 29, 46, 60, 5, 44, 46, 60, 46, 56, 56, 44, 0, 43, 43, 56, 56, 46, 56, 32, 43, 43, 27, 15, 43, 27, 15, 43, 0, 43, 27, 27, 46, 56, 10, 39, 43, 55, 46, 51, 51, 43, 43, 43, 0, 51, 51, 39, 51, 33, 55, 55, 27, 27, 51, 27, 29, 56, 27, 51, 0, 27, 55, 51, 17, 60, 46, 27, 10, 27, 27, 29, 56, 27, 51, 27, 0, 46, 56, 24, 39, 46, 55, 46, 55, 60, 46, 46, 46, 39, 55, 46, 0, 52, 36, 53, 60, 60, 60, 56, 56, 60, 56, 56, 51, 51, 56, 52, 0, 32, 36, 46, 29, 10, 56, 24, 5, 32, 10, 33, 17, 24, 36, 32, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
