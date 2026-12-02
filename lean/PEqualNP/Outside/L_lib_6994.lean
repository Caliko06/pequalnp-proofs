import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6994 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4153877806 : Nat) + (3916433437 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4153877806 : Nat) + (3916433437 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4153877806 : Nat) + (3916433437 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4153877806 : Nat) + (3916433437 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([23, 56, 8, 13, 1, 18, 25, 20, 36, 34, 43, 53, 54, 30] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 60, 27, 21, 21, 22, 27, 22, 55, 55, 55, 55, 55, 22, 60, 0, 40, 60, 57, 58, 57, 60, 60, 58, 58, 60, 60, 60, 27, 40, 0, 12, 9, 0, 9, 12, 44, 42, 42, 60, 60, 14, 21, 60, 12, 0, 9, 27, 9, 21, 45, 47, 47, 45, 60, 15, 21, 57, 9, 9, 0, 19, 9, 21, 37, 33, 41, 49, 55, 27, 22, 58, 0, 27, 19, 0, 27, 22, 50, 50, 58, 55, 50, 22, 27, 57, 9, 9, 9, 27, 0, 21, 60, 58, 57, 57, 60, 27, 22, 60, 12, 21, 21, 22, 21, 0, 4, 50, 60, 21, 22, 22, 55, 60, 44, 45, 37, 50, 60, 4, 0, 38, 47, 37, 38, 60, 55, 58, 42, 47, 33, 50, 58, 50, 38, 0, 42, 55, 50, 58, 55, 58, 42, 47, 41, 58, 57, 60, 47, 42, 0, 57, 58, 58, 55, 60, 60, 45, 49, 55, 57, 21, 37, 55, 57, 0, 55, 60, 55, 60, 60, 60, 55, 50, 60, 22, 38, 50, 58, 55, 0, 22, 22, 60, 14, 15, 27, 22, 27, 22, 60, 58, 58, 60, 22, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
