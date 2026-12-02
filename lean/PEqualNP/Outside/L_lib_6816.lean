import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6816 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1806491625 : Nat) + (4261647672 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1806491625 : Nat) + (4261647672 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1806491625 : Nat) + (4261647672 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1806491625 : Nat) + (4261647672 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([0, 18, 35, 48, 24, 30, 6, 47, 36, 60, 5, 29, 59, 11, 42, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 16, 34, 32, 16, 28, 4, 46, 32, 56, 4, 28, 56, 2, 34, 4, 16, 0, 51, 50, 26, 26, 22, 55, 54, 56, 22, 31, 51, 26, 50, 28, 34, 51, 0, 51, 56, 55, 39, 43, 39, 56, 39, 55, 51, 43, 43, 46, 32, 50, 51, 0, 56, 56, 54, 56, 52, 56, 53, 56, 56, 56, 56, 56, 16, 26, 56, 56, 0, 28, 28, 56, 56, 56, 28, 28, 56, 26, 56, 28, 28, 26, 55, 56, 28, 0, 22, 46, 54, 28, 31, 31, 31, 31, 46, 28, 4, 22, 39, 54, 28, 22, 0, 46, 38, 54, 4, 31, 55, 2, 46, 4, 46, 55, 43, 56, 56, 46, 46, 0, 46, 46, 45, 45, 43, 43, 46, 46, 32, 54, 39, 52, 56, 54, 38, 46, 0, 52, 4, 53, 56, 46, 46, 4, 56, 56, 56, 56, 56, 28, 54, 46, 52, 0, 53, 28, 56, 56, 56, 28, 4, 22, 39, 53, 28, 31, 4, 45, 4, 53, 0, 13, 55, 13, 46, 13, 28, 31, 55, 56, 28, 31, 31, 45, 53, 28, 13, 0, 31, 31, 56, 28, 56, 51, 51, 56, 56, 31, 55, 43, 56, 56, 55, 31, 0, 43, 43, 56, 2, 26, 43, 56, 26, 31, 2, 43, 46, 56, 13, 31, 43, 0, 43, 13, 34, 50, 43, 56, 56, 46, 46, 46, 46, 56, 46, 56, 43, 43, 0, 46, 4, 28, 46, 56, 28, 28, 4, 46, 4, 28, 13, 28, 56, 13, 46, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
