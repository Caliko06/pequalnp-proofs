import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6590 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2843613780 : Nat) + (2591602496 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2843613780 : Nat) + (2591602496 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2843613780 : Nat) + (2591602496 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2843613780 : Nat) + (2591602496 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([24, 42, 9, 57, 12, 45, 60, 17, 51, 53, 63, 29, 2, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 25, 56, 28, 61, 56, 25, 58, 61, 62, 28, 26, 62, 58, 0, 43, 58, 46, 46, 62, 58, 58, 62, 62, 62, 34, 62, 25, 43, 0, 25, 13, 13, 61, 25, 49, 61, 61, 25, 10, 62, 56, 58, 25, 0, 61, 61, 61, 49, 49, 61, 61, 61, 58, 62, 28, 46, 13, 61, 0, 13, 28, 28, 62, 61, 62, 28, 14, 62, 61, 46, 13, 61, 13, 0, 61, 61, 61, 61, 61, 61, 46, 62, 56, 62, 61, 61, 28, 61, 0, 61, 62, 61, 62, 61, 62, 62, 25, 58, 25, 49, 28, 61, 61, 0, 49, 49, 61, 25, 16, 55, 58, 58, 49, 49, 62, 61, 62, 49, 0, 55, 55, 61, 50, 55, 61, 62, 61, 61, 61, 61, 61, 49, 55, 0, 61, 61, 55, 55, 62, 62, 61, 61, 62, 61, 62, 61, 55, 61, 0, 61, 62, 62, 28, 62, 25, 61, 28, 61, 61, 25, 61, 61, 61, 0, 30, 62, 26, 34, 10, 58, 14, 46, 62, 16, 50, 55, 62, 30, 0, 50, 62, 62, 62, 62, 62, 62, 62, 55, 55, 55, 62, 62, 50, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
