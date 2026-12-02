import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7304 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3251821434 : Nat) + (3164812159 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3251821434 : Nat) + (3164812159 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3251821434 : Nat) + (3164812159 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3251821434 : Nat) + (3164812159 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([24, 58, 17, 48, 35, 11, 5, 38, 20, 41, 12, 60, 53, 31] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 56, 25, 56, 57, 27, 29, 62, 28, 57, 28, 56, 57, 29, 56, 0, 57, 56, 51, 43, 62, 62, 62, 57, 62, 62, 62, 62, 25, 57, 0, 16, 51, 27, 21, 54, 21, 57, 29, 57, 21, 29, 56, 56, 16, 0, 51, 57, 52, 54, 52, 57, 56, 56, 52, 62, 57, 51, 51, 51, 0, 43, 39, 39, 54, 43, 47, 62, 51, 51, 27, 43, 27, 57, 43, 0, 13, 47, 29, 43, 13, 62, 57, 27, 29, 62, 21, 52, 39, 13, 0, 39, 21, 13, 13, 52, 21, 29, 62, 62, 54, 54, 39, 47, 39, 0, 54, 47, 46, 62, 54, 62, 28, 62, 21, 52, 54, 29, 21, 54, 0, 57, 28, 52, 52, 29, 57, 57, 57, 57, 43, 43, 13, 47, 57, 0, 13, 57, 57, 57, 28, 62, 29, 56, 47, 13, 13, 46, 28, 13, 0, 28, 52, 29, 56, 62, 57, 56, 62, 62, 52, 62, 52, 57, 28, 0, 52, 62, 57, 62, 21, 52, 51, 57, 21, 54, 52, 57, 52, 52, 0, 29, 29, 62, 29, 62, 51, 27, 29, 62, 29, 57, 29, 62, 29, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
