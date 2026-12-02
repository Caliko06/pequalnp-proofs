import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6682 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3174872873 : Nat) + (1783312884 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3174872873 : Nat) + (1783312884 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3174872873 : Nat) + (1783312884 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3174872873 : Nat) + (1783312884 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([0, 3, 34, 48, 54, 9, 40, 10, 18, 39, 15, 5, 20, 61, 59] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 32, 32, 52, 1, 32, 2, 16, 35, 14, 4, 16, 60, 58, 2, 0, 35, 50, 55, 11, 43, 11, 2, 35, 11, 7, 23, 63, 43, 32, 35, 0, 50, 50, 43, 42, 42, 50, 35, 47, 35, 52, 63, 58, 32, 50, 50, 0, 52, 56, 56, 58, 50, 55, 63, 53, 52, 60, 58, 52, 55, 50, 52, 0, 63, 60, 58, 50, 55, 63, 55, 52, 63, 63, 1, 11, 43, 56, 63, 0, 41, 11, 25, 47, 11, 1, 25, 41, 43, 32, 43, 42, 56, 60, 41, 0, 42, 58, 47, 47, 41, 60, 60, 58, 2, 11, 42, 58, 58, 11, 42, 0, 2, 47, 14, 14, 30, 63, 58, 16, 2, 50, 50, 50, 25, 58, 2, 0, 55, 30, 23, 22, 63, 58, 35, 35, 35, 55, 55, 47, 47, 47, 55, 0, 47, 7, 55, 63, 63, 14, 11, 47, 63, 63, 11, 47, 14, 30, 47, 0, 7, 30, 63, 63, 4, 7, 35, 53, 55, 1, 41, 14, 23, 7, 7, 0, 4, 53, 63, 16, 23, 52, 52, 52, 25, 60, 30, 22, 55, 30, 4, 0, 60, 63, 60, 63, 63, 60, 63, 41, 60, 63, 63, 63, 63, 53, 60, 0, 63, 58, 43, 58, 58, 63, 43, 58, 58, 58, 63, 63, 63, 63, 63, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
