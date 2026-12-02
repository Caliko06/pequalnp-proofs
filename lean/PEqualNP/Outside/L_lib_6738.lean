import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6738 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1114478265 : Nat) + (3684779924 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1114478265 : Nat) + (3684779924 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1114478265 : Nat) + (3684779924 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1114478265 : Nat) + (3684779924 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 18 (fun j i => Nat.testBit (([10, 34, 12, 36, 0, 15, 3, 5, 39, 53, 46, 48, 60, 18, 30, 63, 40, 9] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 14, 44, 8, 14, 11, 14, 47, 61, 14, 58, 58, 26, 26, 58, 8, 11, 2, 0, 44, 38, 32, 47, 35, 38, 38, 54, 38, 50, 58, 50, 58, 58, 32, 43, 14, 44, 0, 44, 8, 14, 14, 13, 47, 61, 44, 52, 44, 28, 28, 61, 44, 13, 44, 38, 44, 0, 32, 47, 38, 37, 38, 52, 44, 52, 52, 54, 54, 61, 44, 45, 8, 32, 8, 32, 0, 14, 2, 1, 38, 52, 44, 32, 52, 2, 28, 61, 32, 8, 14, 47, 14, 47, 14, 0, 11, 13, 47, 61, 47, 61, 61, 31, 31, 47, 47, 13, 11, 35, 14, 38, 2, 11, 0, 1, 35, 51, 47, 51, 61, 2, 31, 51, 43, 11, 14, 38, 13, 37, 1, 13, 1, 0, 37, 37, 47, 52, 61, 23, 31, 61, 45, 13, 47, 38, 47, 38, 38, 47, 35, 37, 0, 37, 47, 54, 61, 54, 54, 47, 47, 47, 61, 54, 61, 52, 52, 61, 51, 37, 37, 0, 61, 52, 61, 54, 61, 61, 61, 61, 14, 38, 44, 44, 44, 47, 47, 47, 47, 61, 0, 58, 44, 58, 14, 47, 44, 47, 58, 50, 52, 52, 32, 61, 51, 52, 54, 52, 58, 0, 52, 50, 58, 61, 32, 49, 58, 58, 44, 52, 52, 61, 61, 61, 61, 61, 44, 52, 0, 58, 28, 61, 44, 61, 26, 50, 28, 54, 2, 31, 2, 23, 54, 54, 58, 50, 58, 0, 26, 58, 58, 27, 26, 58, 28, 54, 28, 31, 31, 31, 54, 61, 14, 58, 28, 26, 0, 31, 58, 31, 58, 58, 61, 61, 61, 47, 51, 61, 47, 61, 47, 61, 61, 58, 31, 0, 61, 61, 8, 32, 44, 44, 32, 47, 43, 45, 47, 61, 44, 32, 44, 58, 58, 61, 0, 8, 11, 43, 13, 45, 8, 13, 11, 13, 47, 61, 47, 49, 61, 27, 31, 61, 8, 0] : List Nat).getD (j.val * 18 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
