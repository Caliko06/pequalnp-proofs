import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7024 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 17 (fun j i => Nat.testBit (([36, 5, 6, 47, 48, 51, 3, 17, 53, 57, 23, 60, 12, 0, 34, 40, 26] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 37, 38, 46, 52, 55, 39, 52, 52, 56, 55, 52, 44, 32, 38, 44, 62, 37, 0, 7, 39, 52, 55, 7, 21, 37, 49, 21, 52, 4, 4, 39, 44, 29, 38, 7, 0, 46, 54, 55, 7, 22, 55, 63, 22, 62, 14, 4, 38, 46, 22, 46, 39, 46, 0, 63, 63, 43, 63, 63, 63, 63, 63, 46, 46, 46, 46, 63, 52, 52, 54, 63, 0, 50, 50, 49, 52, 56, 55, 56, 56, 32, 50, 56, 58, 55, 55, 55, 63, 50, 0, 35, 49, 55, 59, 55, 63, 63, 50, 50, 59, 59, 39, 7, 7, 43, 50, 35, 0, 1, 55, 59, 7, 63, 15, 1, 35, 43, 27, 52, 21, 22, 63, 49, 49, 1, 0, 49, 49, 21, 56, 29, 1, 50, 56, 27, 52, 37, 55, 63, 52, 55, 55, 49, 0, 49, 55, 52, 52, 52, 55, 56, 63, 56, 49, 63, 63, 56, 59, 59, 49, 49, 0, 63, 56, 56, 56, 59, 56, 59, 55, 21, 22, 63, 55, 55, 7, 21, 55, 63, 0, 63, 29, 22, 55, 63, 27, 52, 52, 62, 63, 56, 63, 63, 56, 52, 56, 63, 0, 44, 56, 62, 56, 62, 44, 4, 14, 46, 56, 63, 15, 29, 52, 56, 29, 44, 0, 4, 46, 44, 24, 32, 4, 4, 46, 32, 50, 1, 1, 52, 56, 22, 56, 4, 0, 32, 32, 24, 38, 39, 38, 46, 50, 50, 35, 50, 55, 59, 55, 62, 46, 32, 0, 32, 58, 44, 44, 46, 46, 56, 59, 43, 56, 56, 56, 63, 56, 44, 32, 32, 0, 58, 62, 29, 22, 63, 58, 59, 27, 27, 63, 59, 27, 62, 24, 24, 58, 58, 0] : List Nat).getD (j.val * 17 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
