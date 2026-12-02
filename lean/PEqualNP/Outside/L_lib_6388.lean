import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6388 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2390913757 : Nat) + (2789178603 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2390913757 : Nat) + (2789178603 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2390913757 : Nat) + (2789178603 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2390913757 : Nat) + (2789178603 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([9, 17, 23, 27, 63, 43, 58, 51, 32, 52, 37, 3, 4, 44, 38] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 1, 29, 11, 59, 41, 59, 59, 41, 60, 41, 11, 8, 41, 47, 1, 0, 21, 19, 59, 59, 59, 19, 16, 21, 21, 19, 21, 60, 55, 29, 21, 0, 19, 55, 59, 62, 55, 55, 55, 55, 19, 22, 62, 55, 11, 19, 19, 0, 59, 59, 59, 59, 59, 62, 59, 19, 30, 62, 62, 59, 59, 55, 59, 0, 59, 62, 59, 62, 62, 55, 59, 62, 62, 62, 41, 59, 59, 59, 59, 0, 59, 59, 41, 62, 47, 11, 47, 47, 47, 59, 59, 62, 59, 62, 59, 0, 59, 56, 62, 62, 59, 62, 62, 62, 59, 19, 55, 59, 59, 59, 59, 0, 34, 55, 55, 19, 55, 62, 55, 41, 16, 55, 59, 62, 41, 56, 34, 0, 36, 36, 34, 36, 40, 36, 60, 21, 55, 62, 62, 62, 62, 55, 36, 0, 36, 55, 36, 60, 54, 41, 21, 55, 59, 55, 47, 62, 55, 36, 36, 0, 5, 36, 36, 36, 11, 19, 19, 19, 59, 11, 59, 19, 34, 55, 5, 0, 5, 47, 34, 8, 21, 22, 30, 62, 47, 62, 55, 36, 36, 36, 5, 0, 36, 36, 41, 60, 62, 62, 62, 47, 62, 62, 40, 60, 36, 47, 36, 0, 36, 47, 55, 55, 62, 62, 47, 62, 55, 36, 54, 36, 34, 36, 36, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
