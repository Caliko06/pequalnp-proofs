import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6990 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1989726444 : Nat) + (4254787389 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1989726444 : Nat) + (4254787389 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1989726444 : Nat) + (4254787389 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1989726444 : Nat) + (4254787389 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([25, 49, 5, 36, 20, 12, 26, 41, 56, 59, 61, 46, 6, 34, 19] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 57, 21, 57, 24, 24, 27, 57, 57, 57, 57, 57, 31, 57, 27, 57, 0, 53, 53, 53, 57, 57, 57, 57, 57, 57, 57, 54, 50, 17, 21, 53, 0, 4, 21, 13, 31, 33, 57, 57, 53, 44, 4, 39, 21, 57, 53, 4, 0, 4, 44, 54, 44, 48, 57, 53, 44, 38, 38, 54, 24, 53, 21, 4, 0, 4, 24, 57, 48, 57, 53, 54, 22, 54, 22, 24, 57, 13, 44, 4, 0, 24, 44, 44, 57, 44, 44, 4, 44, 31, 27, 57, 31, 54, 24, 24, 0, 57, 24, 27, 57, 10, 22, 50, 27, 57, 57, 33, 44, 57, 44, 57, 0, 57, 57, 57, 44, 44, 43, 57, 57, 57, 57, 48, 48, 44, 24, 57, 0, 57, 57, 44, 54, 50, 57, 57, 57, 57, 57, 57, 57, 27, 57, 57, 0, 57, 43, 54, 50, 27, 57, 57, 53, 53, 53, 44, 57, 57, 57, 57, 0, 44, 54, 57, 57, 57, 57, 44, 44, 54, 44, 10, 44, 44, 43, 44, 0, 38, 38, 54, 31, 54, 4, 38, 22, 4, 22, 44, 54, 54, 54, 38, 0, 38, 22, 57, 50, 39, 38, 54, 44, 50, 43, 50, 50, 57, 38, 38, 0, 50, 27, 17, 21, 54, 22, 31, 27, 57, 57, 27, 57, 54, 22, 50, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
