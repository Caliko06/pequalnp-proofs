import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6574 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3133438605 : Nat) + (1000536041 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3133438605 : Nat) + (1000536041 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3133438605 : Nat) + (1000536041 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3133438605 : Nat) + (1000536041 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([22, 2, 32, 35, 38, 42, 14, 55, 49, 59, 11, 31, 56, 28] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 6, 54, 54, 54, 62, 30, 54, 54, 63, 30, 30, 62, 30, 6, 0, 34, 34, 34, 34, 10, 54, 51, 58, 10, 30, 58, 30, 54, 34, 0, 34, 36, 34, 36, 54, 48, 58, 43, 63, 48, 52, 54, 34, 34, 0, 34, 43, 43, 51, 51, 51, 43, 63, 58, 63, 54, 34, 36, 34, 0, 34, 6, 54, 54, 63, 43, 63, 62, 62, 62, 34, 34, 43, 34, 0, 10, 63, 58, 58, 43, 63, 58, 62, 30, 10, 36, 43, 6, 10, 0, 63, 63, 63, 15, 30, 62, 30, 54, 54, 54, 51, 54, 63, 63, 0, 51, 63, 63, 63, 63, 63, 54, 51, 48, 51, 54, 58, 63, 51, 0, 51, 51, 63, 48, 52, 63, 58, 58, 51, 63, 58, 63, 63, 51, 0, 43, 63, 58, 63, 30, 10, 43, 43, 43, 43, 15, 63, 51, 43, 0, 15, 58, 30, 30, 30, 63, 63, 63, 63, 30, 63, 63, 63, 15, 0, 63, 30, 62, 58, 48, 58, 62, 58, 62, 63, 48, 58, 58, 63, 0, 24, 30, 30, 52, 63, 62, 62, 30, 63, 52, 63, 30, 30, 24, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
