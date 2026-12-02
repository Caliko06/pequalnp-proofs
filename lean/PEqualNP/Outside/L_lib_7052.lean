import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7052 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3158024146 : Nat) + (568730477 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3158024146 : Nat) + (568730477 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3158024146 : Nat) + (568730477 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3158024146 : Nat) + (568730477 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([35, 32, 56, 1, 19, 16, 49, 55, 50, 6, 37, 41, 12, 29, 15, 26] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 33, 59, 33, 51, 51, 51, 51, 51, 39, 39, 43, 47, 63, 47, 59, 33, 0, 48, 33, 51, 48, 48, 52, 48, 36, 36, 33, 44, 60, 47, 58, 59, 48, 0, 57, 59, 48, 57, 63, 58, 62, 60, 57, 60, 60, 63, 58, 33, 33, 57, 0, 3, 0, 33, 51, 51, 5, 33, 33, 13, 25, 13, 25, 51, 51, 59, 3, 0, 18, 51, 51, 51, 23, 51, 59, 30, 25, 23, 18, 51, 48, 48, 0, 18, 0, 48, 52, 48, 22, 52, 57, 24, 25, 30, 24, 51, 48, 57, 33, 51, 48, 0, 51, 51, 52, 33, 57, 60, 57, 63, 59, 51, 52, 63, 51, 51, 52, 51, 0, 51, 39, 39, 63, 63, 63, 63, 63, 51, 48, 58, 51, 51, 48, 51, 51, 0, 22, 52, 59, 62, 63, 63, 58, 39, 36, 62, 5, 23, 22, 52, 39, 22, 0, 39, 47, 14, 30, 14, 30, 39, 36, 60, 33, 51, 52, 33, 39, 52, 39, 0, 33, 44, 13, 47, 63, 43, 33, 57, 33, 59, 57, 57, 63, 59, 47, 33, 0, 44, 57, 47, 59, 47, 44, 60, 13, 30, 24, 60, 63, 62, 14, 44, 44, 0, 13, 14, 30, 63, 60, 60, 25, 25, 25, 57, 63, 63, 30, 13, 57, 13, 0, 13, 30, 47, 47, 63, 13, 23, 30, 63, 63, 63, 14, 47, 47, 14, 13, 0, 30, 59, 58, 58, 25, 18, 24, 59, 63, 58, 30, 63, 59, 30, 30, 30, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
