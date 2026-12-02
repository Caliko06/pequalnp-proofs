import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7014 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1488531329 : Nat) + (2197422461 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1488531329 : Nat) + (2197422461 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1488531329 : Nat) + (2197422461 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1488531329 : Nat) + (2197422461 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([7, 13, 30, 57, 63, 10, 27, 40, 16, 51, 21, 37, 54, 34] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 31, 61, 47, 15, 31, 47, 22, 39, 5, 39, 39, 39, 15, 0, 31, 61, 61, 15, 31, 45, 29, 61, 29, 45, 62, 47, 31, 31, 0, 62, 62, 26, 31, 62, 26, 62, 31, 62, 62, 62, 61, 61, 62, 0, 61, 59, 59, 56, 56, 59, 61, 61, 62, 59, 47, 61, 62, 61, 0, 62, 59, 62, 62, 59, 61, 61, 62, 62, 15, 15, 26, 59, 62, 0, 26, 42, 26, 59, 31, 47, 62, 42, 31, 31, 31, 59, 59, 26, 0, 59, 26, 59, 31, 61, 62, 59, 47, 45, 62, 56, 62, 42, 59, 0, 56, 59, 61, 45, 62, 42, 22, 29, 26, 56, 62, 26, 26, 56, 0, 50, 17, 48, 50, 50, 39, 61, 62, 59, 59, 59, 59, 59, 50, 0, 17, 39, 50, 50, 5, 29, 31, 61, 61, 31, 31, 61, 17, 17, 0, 5, 22, 50, 39, 45, 62, 61, 61, 47, 61, 45, 48, 39, 5, 0, 39, 39, 39, 62, 62, 62, 62, 62, 62, 62, 50, 50, 22, 39, 0, 50, 39, 47, 62, 59, 62, 42, 59, 42, 50, 50, 50, 39, 50, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
