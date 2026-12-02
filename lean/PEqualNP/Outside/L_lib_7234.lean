import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7234 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((810478497 : Nat) + (1714415817 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((810478497 : Nat) + (1714415817 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((810478497 : Nat) + (1714415817 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((810478497 : Nat) + (1714415817 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([22, 28, 8, 32, 62, 14, 38, 35, 11, 5, 45, 17, 50, 57] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 30, 30, 54, 54, 30, 54, 55, 31, 23, 63, 23, 54, 63, 30, 0, 24, 60, 60, 30, 60, 63, 31, 21, 60, 25, 60, 60, 30, 24, 0, 40, 60, 12, 44, 42, 10, 12, 44, 25, 56, 56, 54, 60, 40, 0, 60, 44, 36, 34, 42, 37, 44, 33, 34, 56, 54, 60, 60, 60, 0, 30, 54, 63, 63, 63, 63, 63, 54, 63, 30, 30, 12, 44, 30, 0, 6, 42, 10, 12, 44, 31, 54, 63, 54, 60, 44, 36, 54, 6, 0, 34, 42, 37, 44, 55, 54, 63, 55, 63, 42, 34, 63, 42, 34, 0, 3, 37, 41, 33, 34, 59, 31, 31, 10, 42, 63, 10, 42, 3, 0, 3, 41, 27, 59, 59, 23, 21, 12, 37, 63, 12, 37, 37, 3, 0, 37, 21, 55, 41, 63, 60, 44, 44, 63, 44, 44, 41, 41, 37, 0, 41, 63, 41, 23, 25, 25, 33, 63, 31, 55, 33, 27, 21, 41, 0, 16, 25, 54, 60, 56, 34, 54, 54, 54, 34, 59, 55, 63, 16, 0, 59, 63, 60, 56, 56, 63, 63, 63, 59, 59, 41, 41, 25, 59, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
