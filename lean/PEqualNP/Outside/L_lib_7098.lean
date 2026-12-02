import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7098 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1945804641 : Nat) + (3784452793 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1945804641 : Nat) + (3784452793 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1945804641 : Nat) + (3784452793 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1945804641 : Nat) + (3784452793 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([6, 15, 49, 56, 0, 10, 12, 5, 36, 19, 25, 20, 62, 55, 35, 41, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 14, 54, 60, 4, 14, 14, 7, 38, 18, 31, 4, 54, 54, 38, 47, 60, 14, 0, 59, 60, 14, 14, 14, 13, 47, 31, 31, 31, 47, 47, 47, 47, 47, 54, 59, 0, 57, 48, 59, 60, 53, 53, 51, 57, 53, 60, 53, 51, 57, 57, 60, 60, 57, 0, 48, 58, 60, 60, 60, 59, 57, 60, 60, 60, 59, 57, 60, 4, 14, 48, 48, 0, 2, 4, 4, 4, 18, 16, 16, 60, 54, 34, 40, 60, 14, 14, 59, 58, 2, 0, 14, 14, 46, 27, 27, 26, 58, 59, 42, 42, 60, 14, 14, 60, 60, 4, 14, 0, 13, 44, 31, 13, 4, 60, 60, 47, 44, 60, 7, 13, 53, 60, 4, 14, 13, 0, 4, 7, 13, 4, 60, 53, 33, 33, 53, 38, 47, 53, 60, 4, 46, 44, 4, 0, 54, 60, 4, 60, 54, 38, 44, 60, 18, 31, 51, 59, 18, 27, 31, 7, 54, 0, 27, 18, 59, 51, 51, 59, 59, 31, 31, 57, 57, 16, 27, 13, 13, 60, 27, 0, 16, 60, 59, 59, 57, 57, 4, 31, 53, 60, 16, 26, 4, 4, 4, 18, 16, 0, 60, 54, 54, 60, 60, 54, 47, 60, 60, 60, 58, 60, 60, 60, 59, 60, 60, 0, 54, 59, 60, 60, 54, 47, 53, 60, 54, 59, 60, 53, 54, 51, 59, 54, 54, 0, 51, 59, 53, 38, 47, 51, 59, 34, 42, 47, 33, 38, 51, 59, 54, 59, 51, 0, 33, 59, 47, 47, 57, 57, 40, 42, 44, 33, 44, 59, 57, 60, 60, 59, 33, 0, 57, 60, 47, 57, 60, 60, 60, 60, 53, 60, 59, 57, 60, 60, 53, 59, 57, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
