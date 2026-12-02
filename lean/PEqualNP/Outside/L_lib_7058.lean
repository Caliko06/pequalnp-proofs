import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7058 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2662955981 : Nat) + (3668420656 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2662955981 : Nat) + (3668420656 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2662955981 : Nat) + (3668420656 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2662955981 : Nat) + (3668420656 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([26, 36, 50, 14, 16, 28, 62, 2, 8, 45, 43, 25, 49, 19, 21] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 58, 30, 24, 30, 58, 18, 24, 61, 58, 24, 58, 18, 30, 58, 0, 54, 46, 52, 52, 54, 38, 44, 44, 46, 61, 52, 54, 52, 58, 54, 0, 58, 18, 58, 58, 34, 58, 61, 58, 58, 51, 51, 54, 30, 46, 58, 0, 30, 30, 46, 10, 10, 46, 46, 30, 61, 30, 30, 24, 52, 18, 30, 0, 24, 58, 18, 24, 61, 58, 24, 17, 18, 17, 30, 52, 58, 30, 24, 0, 30, 30, 24, 61, 61, 29, 61, 30, 29, 58, 54, 58, 46, 58, 30, 0, 58, 58, 61, 58, 61, 61, 58, 61, 18, 38, 34, 10, 18, 30, 58, 0, 10, 46, 42, 24, 51, 18, 22, 24, 44, 58, 10, 24, 24, 58, 10, 0, 44, 42, 24, 56, 24, 29, 61, 44, 61, 46, 61, 61, 61, 46, 44, 0, 41, 61, 61, 61, 61, 58, 46, 58, 46, 58, 61, 58, 42, 42, 41, 0, 41, 51, 51, 61, 24, 61, 58, 30, 24, 29, 61, 24, 24, 61, 41, 0, 17, 17, 29, 58, 52, 51, 61, 17, 61, 61, 51, 56, 61, 51, 17, 0, 51, 17, 18, 54, 51, 30, 18, 30, 58, 18, 24, 61, 51, 17, 51, 0, 17, 30, 52, 54, 30, 17, 29, 61, 22, 29, 61, 61, 29, 17, 17, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
