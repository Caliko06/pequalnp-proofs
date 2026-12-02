import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6736 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((900758895 : Nat) + (2873947875 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((900758895 : Nat) + (2873947875 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((900758895 : Nat) + (2873947875 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((900758895 : Nat) + (2873947875 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([23, 20, 51, 54, 56, 26, 11, 6, 42, 0, 5, 39, 41, 63, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 22, 55, 55, 62, 31, 31, 22, 62, 22, 7, 55, 55, 55, 31, 22, 0, 55, 52, 60, 30, 31, 22, 62, 16, 4, 55, 60, 62, 4, 55, 55, 0, 55, 58, 58, 43, 55, 58, 49, 55, 55, 49, 55, 62, 55, 52, 55, 0, 62, 62, 62, 22, 62, 52, 55, 55, 62, 62, 62, 62, 60, 58, 62, 0, 58, 58, 62, 58, 48, 60, 62, 40, 62, 60, 31, 30, 58, 62, 58, 0, 27, 30, 58, 18, 31, 62, 58, 62, 30, 31, 31, 43, 62, 58, 27, 0, 15, 43, 9, 15, 43, 43, 43, 15, 22, 22, 55, 22, 62, 30, 15, 0, 34, 4, 7, 7, 43, 62, 4, 62, 62, 58, 62, 58, 58, 43, 34, 0, 40, 43, 43, 43, 62, 40, 22, 16, 49, 52, 48, 18, 9, 4, 40, 0, 4, 36, 40, 62, 4, 7, 4, 55, 55, 60, 31, 15, 7, 43, 4, 0, 7, 9, 55, 4, 55, 55, 55, 55, 62, 62, 43, 7, 43, 36, 7, 0, 43, 55, 36, 55, 60, 49, 62, 40, 58, 43, 43, 43, 40, 9, 43, 0, 43, 40, 55, 62, 55, 62, 62, 62, 43, 62, 62, 62, 55, 55, 43, 0, 62, 31, 4, 62, 62, 60, 30, 15, 4, 40, 4, 4, 36, 40, 62, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
