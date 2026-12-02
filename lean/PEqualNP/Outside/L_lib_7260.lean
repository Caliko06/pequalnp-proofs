import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7260 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3851206636 : Nat) + (2746504855 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3851206636 : Nat) + (2746504855 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3851206636 : Nat) + (2746504855 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3851206636 : Nat) + (2746504855 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([30, 33, 36, 46, 57, 24, 12, 5, 29, 53, 39, 6, 11, 19, 34] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 62, 62, 62, 28, 28, 28, 28, 62, 62, 22, 27, 27, 62, 62, 0, 37, 47, 49, 49, 45, 37, 49, 49, 37, 38, 43, 51, 35, 62, 37, 0, 38, 60, 60, 4, 37, 60, 37, 38, 38, 47, 54, 38, 62, 47, 38, 0, 62, 62, 14, 47, 62, 62, 47, 38, 47, 62, 38, 62, 49, 60, 62, 0, 25, 60, 49, 25, 49, 59, 62, 59, 59, 59, 28, 49, 60, 62, 25, 0, 28, 28, 28, 60, 62, 28, 27, 27, 58, 28, 45, 4, 14, 60, 28, 0, 4, 28, 60, 47, 14, 14, 28, 40, 28, 37, 37, 47, 49, 28, 4, 0, 21, 37, 37, 4, 1, 21, 38, 28, 49, 60, 62, 25, 28, 28, 21, 0, 21, 47, 28, 27, 27, 62, 62, 49, 37, 62, 49, 60, 60, 37, 21, 0, 37, 54, 59, 51, 54, 62, 37, 38, 47, 59, 62, 47, 37, 47, 37, 0, 38, 47, 51, 38, 22, 38, 38, 38, 62, 28, 14, 4, 28, 54, 38, 0, 14, 22, 38, 27, 43, 47, 47, 59, 27, 14, 1, 27, 59, 47, 14, 0, 27, 43, 27, 51, 54, 62, 59, 27, 28, 21, 27, 51, 51, 22, 27, 0, 51, 62, 35, 38, 38, 59, 58, 40, 38, 62, 54, 38, 38, 43, 51, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
