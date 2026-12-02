import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6316 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((169120499 : Nat) + (3378510297 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((169120499 : Nat) + (3378510297 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((169120499 : Nat) + (3378510297 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((169120499 : Nat) + (3378510297 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([18, 9, 27, 49, 56, 0, 12, 20, 45, 35, 15, 6, 54, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 26, 26, 19, 58, 16, 30, 22, 61, 34, 31, 22, 22, 58, 26, 0, 11, 57, 57, 8, 13, 29, 41, 41, 13, 14, 61, 61, 26, 11, 0, 57, 58, 26, 31, 31, 61, 19, 31, 31, 58, 31, 19, 57, 57, 0, 57, 33, 61, 53, 61, 33, 61, 55, 55, 61, 58, 57, 58, 57, 0, 24, 60, 60, 61, 58, 61, 60, 60, 61, 16, 8, 26, 33, 24, 0, 8, 16, 41, 34, 14, 2, 34, 61, 30, 13, 31, 61, 60, 8, 0, 28, 13, 42, 14, 14, 60, 61, 22, 29, 31, 53, 60, 16, 28, 0, 61, 55, 31, 22, 22, 61, 61, 41, 61, 61, 61, 41, 13, 61, 0, 41, 13, 37, 61, 61, 34, 41, 19, 33, 58, 34, 42, 55, 41, 0, 11, 34, 55, 55, 31, 13, 31, 61, 61, 14, 14, 31, 13, 11, 0, 14, 55, 31, 22, 14, 31, 55, 60, 2, 14, 22, 37, 34, 14, 0, 22, 55, 22, 61, 58, 55, 60, 34, 60, 22, 61, 55, 55, 22, 0, 55, 58, 61, 31, 61, 61, 61, 61, 61, 61, 55, 31, 55, 55, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
