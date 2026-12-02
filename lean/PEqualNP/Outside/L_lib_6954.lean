import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6954 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1332387269 : Nat) + (3031845157 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1332387269 : Nat) + (3031845157 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1332387269 : Nat) + (3031845157 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1332387269 : Nat) + (3031845157 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([46, 12, 37, 43, 15, 6, 30, 58, 34, 40, 10, 49, 19, 52, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 44, 47, 47, 47, 38, 62, 62, 42, 44, 42, 62, 62, 62, 62, 44, 0, 45, 47, 14, 14, 28, 62, 44, 44, 14, 57, 31, 44, 62, 47, 45, 0, 47, 47, 39, 62, 62, 39, 45, 47, 33, 51, 36, 47, 47, 47, 47, 0, 47, 47, 62, 59, 42, 42, 42, 59, 59, 62, 59, 47, 14, 47, 47, 0, 14, 31, 62, 47, 47, 14, 59, 31, 62, 47, 38, 14, 39, 47, 14, 0, 14, 62, 38, 44, 14, 54, 23, 54, 62, 62, 28, 62, 62, 31, 14, 0, 62, 62, 62, 14, 62, 31, 62, 62, 62, 62, 62, 59, 62, 62, 62, 0, 42, 56, 42, 59, 59, 62, 62, 42, 44, 39, 42, 47, 38, 62, 42, 0, 42, 42, 51, 51, 54, 62, 44, 44, 45, 42, 47, 44, 62, 56, 42, 0, 42, 57, 59, 56, 62, 42, 14, 47, 42, 14, 14, 14, 42, 42, 42, 0, 59, 18, 62, 62, 62, 57, 33, 59, 59, 54, 62, 59, 51, 57, 59, 0, 51, 48, 59, 62, 31, 51, 59, 31, 23, 31, 59, 51, 59, 18, 51, 0, 54, 59, 62, 44, 36, 62, 62, 54, 62, 62, 54, 56, 62, 48, 54, 0, 62, 62, 62, 47, 59, 47, 62, 62, 62, 62, 62, 62, 59, 59, 62, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
