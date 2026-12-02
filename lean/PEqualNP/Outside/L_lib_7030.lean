import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7030 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((372500722 : Nat) + (1330013073 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([11, 26, 28, 39, 13, 1, 16, 32, 4, 14, 41, 59, 49, 62] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 27, 31, 47, 9, 9, 27, 43, 12, 10, 43, 43, 51, 63, 27, 0, 30, 63, 31, 27, 24, 48, 30, 30, 43, 27, 51, 30, 31, 30, 0, 63, 29, 29, 24, 60, 12, 30, 61, 63, 61, 60, 47, 63, 63, 0, 47, 37, 55, 38, 38, 47, 47, 63, 55, 63, 9, 31, 29, 47, 0, 9, 29, 44, 12, 12, 9, 63, 61, 63, 9, 27, 29, 37, 9, 0, 0, 33, 0, 12, 33, 51, 33, 63, 27, 24, 24, 55, 29, 0, 0, 48, 0, 30, 48, 51, 48, 60, 43, 48, 60, 38, 44, 33, 48, 0, 0, 44, 33, 51, 48, 60, 12, 30, 12, 38, 12, 0, 0, 0, 0, 12, 44, 63, 53, 60, 10, 30, 30, 47, 12, 12, 30, 44, 12, 0, 47, 63, 63, 30, 43, 43, 61, 47, 9, 33, 48, 33, 44, 47, 0, 43, 33, 63, 43, 27, 63, 63, 63, 51, 51, 51, 63, 63, 43, 0, 51, 63, 51, 51, 61, 55, 61, 33, 48, 48, 53, 63, 33, 51, 0, 63, 63, 30, 60, 63, 63, 63, 60, 60, 60, 30, 63, 63, 63, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
