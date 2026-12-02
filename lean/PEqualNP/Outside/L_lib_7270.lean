import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7270 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1450116604 : Nat) + (548626071 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1450116604 : Nat) + (548626071 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1450116604 : Nat) + (548626071 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1450116604 : Nat) + (548626071 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([8, 25, 28, 61, 55, 21, 43, 46, 33, 34, 52, 4, 3, 16, 26] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 24, 24, 60, 63, 29, 40, 40, 40, 40, 60, 12, 11, 24, 24, 24, 0, 29, 57, 63, 29, 59, 63, 57, 59, 60, 29, 27, 24, 27, 24, 29, 0, 60, 63, 29, 63, 62, 60, 62, 60, 20, 31, 24, 24, 60, 57, 60, 0, 63, 29, 63, 63, 57, 63, 60, 60, 63, 60, 63, 63, 63, 63, 63, 0, 23, 63, 63, 51, 54, 54, 54, 51, 54, 63, 29, 29, 29, 29, 23, 0, 63, 63, 37, 54, 20, 20, 23, 20, 31, 40, 59, 63, 63, 63, 63, 0, 47, 35, 35, 63, 47, 35, 59, 59, 40, 63, 62, 63, 63, 63, 47, 0, 47, 38, 62, 38, 47, 62, 62, 40, 57, 60, 57, 51, 37, 35, 47, 0, 35, 37, 37, 35, 1, 59, 40, 59, 62, 63, 54, 54, 35, 38, 35, 0, 54, 38, 35, 50, 58, 60, 60, 60, 60, 54, 20, 63, 62, 37, 54, 0, 20, 54, 20, 62, 12, 29, 20, 60, 54, 20, 47, 38, 37, 38, 20, 0, 1, 20, 24, 11, 27, 31, 63, 51, 23, 35, 47, 35, 35, 54, 1, 0, 1, 27, 24, 24, 24, 60, 54, 20, 59, 62, 1, 50, 20, 20, 1, 0, 24, 24, 27, 24, 63, 63, 31, 59, 62, 59, 58, 62, 24, 27, 24, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
