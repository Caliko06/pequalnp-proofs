import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7018 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2996017356 : Nat) + (2001360615 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2996017356 : Nat) + (2001360615 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2996017356 : Nat) + (2001360615 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2996017356 : Nat) + (2001360615 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([51, 20, 12, 17, 41, 32, 37, 29, 23, 11, 2, 54, 56, 42] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 55, 63, 19, 59, 50, 55, 63, 55, 59, 50, 55, 59, 59, 55, 0, 4, 21, 53, 52, 53, 21, 22, 30, 22, 52, 52, 52, 63, 4, 0, 24, 45, 40, 45, 13, 30, 14, 14, 52, 40, 40, 19, 21, 24, 0, 9, 48, 53, 21, 21, 27, 19, 55, 48, 59, 59, 53, 45, 9, 0, 40, 45, 45, 63, 43, 43, 63, 40, 43, 50, 52, 40, 48, 40, 0, 36, 53, 55, 43, 0, 52, 48, 40, 55, 53, 45, 53, 45, 36, 0, 53, 55, 47, 36, 55, 53, 47, 63, 21, 13, 21, 45, 53, 53, 0, 21, 27, 30, 63, 24, 63, 55, 22, 30, 21, 63, 55, 55, 21, 0, 27, 22, 55, 63, 63, 59, 30, 14, 27, 43, 43, 47, 27, 27, 0, 10, 63, 59, 43, 50, 22, 14, 19, 43, 0, 36, 30, 22, 10, 0, 50, 50, 10, 55, 52, 52, 55, 63, 52, 55, 63, 55, 63, 50, 0, 52, 50, 59, 52, 40, 48, 40, 48, 53, 24, 63, 59, 50, 52, 0, 40, 59, 52, 40, 59, 43, 40, 47, 63, 63, 43, 10, 50, 40, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
