import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7158 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((382943659 : Nat) + (2865983774 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((382943659 : Nat) + (2865983774 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((382943659 : Nat) + (2865983774 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((382943659 : Nat) + (2865983774 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([26, 14, 28, 34, 36, 40, 45, 59, 25, 48, 0, 33, 5, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 30, 30, 58, 62, 58, 62, 58, 27, 58, 24, 58, 31, 62, 30, 0, 30, 42, 38, 42, 47, 62, 31, 62, 12, 47, 15, 62, 30, 30, 0, 62, 60, 60, 60, 62, 29, 60, 24, 60, 29, 62, 58, 42, 62, 0, 38, 42, 47, 58, 58, 50, 32, 32, 39, 50, 62, 38, 60, 38, 0, 32, 37, 62, 60, 32, 32, 37, 37, 38, 58, 42, 60, 42, 32, 0, 41, 58, 56, 56, 32, 41, 41, 62, 62, 47, 60, 47, 37, 41, 0, 47, 41, 60, 41, 41, 37, 62, 58, 62, 62, 58, 62, 58, 47, 0, 27, 58, 58, 51, 53, 62, 27, 31, 29, 58, 60, 56, 41, 27, 0, 56, 24, 41, 29, 62, 58, 62, 60, 50, 32, 56, 60, 58, 56, 0, 32, 32, 53, 50, 24, 12, 24, 32, 32, 32, 41, 58, 24, 32, 0, 32, 4, 50, 58, 47, 60, 32, 37, 41, 41, 51, 41, 32, 32, 0, 37, 53, 31, 15, 29, 39, 37, 41, 37, 53, 29, 53, 4, 37, 0, 53, 62, 62, 62, 50, 38, 62, 62, 62, 62, 50, 50, 53, 53, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
