import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6866 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4180538193 : Nat) + (2455562701 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4180538193 : Nat) + (2455562701 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4180538193 : Nat) + (2455562701 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4180538193 : Nat) + (2455562701 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([57, 21, 27, 52, 63, 45, 9, 30, 4, 40, 24, 43, 46, 34, 18] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 61, 59, 61, 61, 61, 41, 62, 61, 56, 56, 59, 62, 59, 59, 61, 0, 25, 53, 61, 61, 25, 23, 20, 61, 25, 61, 62, 55, 23, 59, 25, 0, 62, 59, 61, 25, 26, 26, 59, 26, 59, 62, 59, 26, 61, 53, 62, 0, 62, 61, 61, 62, 36, 56, 56, 62, 62, 48, 48, 61, 61, 59, 62, 0, 61, 61, 62, 62, 62, 62, 59, 62, 62, 62, 61, 61, 61, 61, 61, 0, 41, 62, 44, 44, 61, 41, 44, 44, 62, 41, 25, 25, 61, 61, 41, 0, 26, 5, 41, 25, 41, 44, 42, 26, 62, 23, 26, 62, 62, 62, 26, 0, 22, 62, 26, 62, 62, 62, 26, 61, 20, 26, 36, 62, 44, 5, 22, 0, 44, 20, 44, 44, 36, 22, 56, 61, 59, 56, 62, 44, 41, 62, 44, 0, 56, 42, 44, 42, 58, 56, 25, 26, 56, 62, 61, 25, 26, 20, 56, 0, 59, 62, 58, 26, 59, 61, 59, 62, 59, 41, 41, 62, 44, 42, 59, 0, 42, 42, 59, 62, 62, 62, 62, 62, 44, 44, 62, 44, 44, 62, 42, 0, 42, 62, 59, 55, 59, 48, 62, 44, 42, 62, 36, 42, 58, 42, 42, 0, 2, 59, 23, 26, 48, 62, 62, 26, 26, 22, 58, 26, 59, 62, 2, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
