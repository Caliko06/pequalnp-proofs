import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6986 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1848999470 : Nat) + (3240599481 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1848999470 : Nat) + (3240599481 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1848999470 : Nat) + (3240599481 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1848999470 : Nat) + (3240599481 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([20, 49, 50, 56, 36, 12, 63, 39, 30, 2, 42, 1, 27, 29] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 52, 54, 60, 52, 28, 61, 55, 28, 22, 60, 17, 31, 28, 52, 0, 51, 57, 52, 61, 61, 55, 61, 51, 59, 33, 59, 61, 54, 51, 0, 58, 54, 60, 59, 55, 58, 34, 58, 51, 59, 61, 60, 57, 58, 0, 60, 60, 61, 61, 60, 58, 58, 57, 59, 61, 52, 52, 54, 60, 0, 4, 61, 38, 60, 38, 46, 33, 61, 61, 28, 61, 60, 60, 4, 0, 61, 46, 28, 8, 46, 8, 31, 28, 61, 61, 59, 61, 61, 61, 0, 55, 31, 59, 59, 61, 59, 61, 55, 55, 55, 61, 38, 46, 55, 0, 55, 38, 46, 33, 59, 61, 28, 61, 58, 60, 60, 28, 31, 55, 0, 22, 58, 31, 31, 31, 22, 51, 34, 58, 38, 8, 59, 38, 22, 0, 34, 0, 19, 31, 60, 59, 58, 58, 46, 46, 59, 46, 58, 34, 0, 34, 59, 61, 17, 33, 51, 57, 33, 8, 61, 33, 31, 0, 34, 0, 19, 17, 31, 59, 59, 59, 61, 31, 59, 59, 31, 19, 59, 19, 0, 31, 28, 61, 61, 61, 61, 28, 61, 61, 31, 31, 61, 17, 31, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
