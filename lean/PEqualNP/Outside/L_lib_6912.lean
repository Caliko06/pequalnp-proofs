import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6912 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((565760207 : Nat) + (1763702394 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((565760207 : Nat) + (1763702394 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((565760207 : Nat) + (1763702394 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((565760207 : Nat) + (1763702394 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([24, 42, 62, 59, 12, 20, 29, 47, 36, 41, 48, 0, 35, 23, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 60, 58, 28, 28, 28, 63, 60, 57, 16, 16, 58, 31, 30, 58, 0, 58, 58, 40, 60, 63, 43, 40, 43, 58, 40, 43, 63, 34, 60, 58, 0, 63, 60, 60, 63, 63, 60, 63, 60, 60, 63, 63, 54, 58, 58, 63, 0, 63, 63, 63, 63, 63, 57, 58, 58, 43, 63, 63, 28, 40, 60, 63, 0, 28, 28, 13, 4, 40, 60, 8, 43, 31, 4, 28, 60, 60, 63, 28, 0, 28, 63, 4, 60, 16, 16, 55, 22, 22, 28, 63, 63, 63, 28, 28, 0, 63, 60, 57, 60, 28, 63, 31, 31, 63, 43, 63, 63, 13, 63, 63, 0, 39, 43, 63, 43, 43, 63, 39, 60, 40, 60, 63, 4, 4, 60, 39, 0, 40, 32, 32, 39, 55, 4, 57, 43, 63, 57, 40, 60, 57, 43, 40, 0, 57, 40, 43, 63, 43, 16, 58, 60, 58, 60, 16, 60, 63, 32, 57, 0, 32, 34, 55, 54, 16, 40, 60, 58, 8, 16, 28, 43, 32, 40, 32, 0, 34, 22, 4, 58, 43, 63, 43, 43, 55, 63, 43, 39, 43, 34, 34, 0, 55, 39, 31, 63, 63, 63, 31, 22, 31, 63, 55, 63, 55, 22, 55, 0, 22, 30, 34, 54, 63, 4, 22, 31, 39, 4, 43, 54, 4, 39, 22, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
