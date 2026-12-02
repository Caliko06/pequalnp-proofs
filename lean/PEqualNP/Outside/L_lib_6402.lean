import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6402 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3553562219 : Nat) + (1570992401 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3553562219 : Nat) + (1570992401 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3553562219 : Nat) + (1570992401 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3553562219 : Nat) + (1570992401 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([5, 6, 10, 45, 59, 31, 55, 36, 46, 28, 0, 49, 18, 3, 25] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 7, 15, 37, 63, 29, 39, 37, 47, 29, 4, 37, 21, 7, 29, 7, 0, 14, 47, 63, 15, 54, 38, 38, 20, 4, 54, 2, 7, 29, 15, 14, 0, 47, 43, 27, 63, 42, 42, 26, 8, 57, 26, 2, 27, 37, 47, 47, 0, 63, 63, 63, 37, 47, 61, 41, 61, 63, 47, 61, 63, 63, 43, 63, 0, 63, 63, 63, 63, 63, 57, 57, 51, 51, 57, 29, 15, 27, 63, 63, 0, 63, 63, 63, 29, 29, 63, 27, 27, 29, 39, 54, 63, 63, 63, 63, 0, 54, 63, 63, 54, 51, 54, 51, 63, 37, 38, 42, 37, 63, 63, 54, 0, 38, 52, 4, 52, 54, 39, 61, 47, 38, 42, 47, 63, 63, 63, 38, 0, 14, 42, 63, 54, 47, 63, 29, 20, 26, 61, 63, 29, 63, 52, 14, 0, 20, 61, 26, 29, 29, 4, 4, 8, 41, 57, 29, 54, 4, 42, 20, 0, 33, 2, 2, 8, 37, 54, 57, 61, 57, 63, 51, 52, 63, 61, 33, 0, 51, 51, 57, 21, 2, 26, 63, 51, 27, 54, 54, 54, 26, 2, 51, 0, 2, 27, 7, 7, 2, 47, 51, 27, 51, 39, 47, 29, 2, 51, 2, 0, 27, 29, 29, 27, 61, 57, 29, 63, 61, 63, 29, 8, 57, 27, 27, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
