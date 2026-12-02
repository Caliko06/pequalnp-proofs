import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6916 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((678138305 : Nat) + (2073916583 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((678138305 : Nat) + (2073916583 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((678138305 : Nat) + (2073916583 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((678138305 : Nat) + (2073916583 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([15, 6, 12, 29, 17, 0, 33, 39, 45, 52, 57, 27, 50, 62, 42] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 14, 14, 31, 31, 14, 47, 47, 47, 63, 63, 31, 63, 63, 47, 14, 0, 14, 31, 23, 4, 38, 38, 47, 54, 63, 31, 54, 54, 38, 14, 14, 0, 28, 28, 4, 41, 47, 13, 36, 41, 31, 58, 30, 40, 31, 31, 28, 0, 25, 28, 53, 63, 13, 53, 25, 31, 63, 63, 63, 31, 23, 28, 25, 0, 1, 49, 53, 53, 53, 49, 25, 49, 63, 58, 14, 4, 4, 28, 1, 0, 1, 38, 41, 36, 49, 26, 18, 58, 40, 47, 38, 41, 53, 49, 1, 0, 35, 41, 53, 49, 49, 49, 63, 43, 47, 38, 47, 63, 53, 38, 35, 0, 47, 54, 63, 63, 54, 63, 47, 47, 47, 13, 13, 53, 41, 41, 47, 0, 53, 41, 63, 63, 63, 47, 63, 54, 36, 53, 53, 36, 53, 54, 53, 0, 53, 63, 54, 54, 58, 63, 63, 41, 25, 49, 49, 49, 63, 41, 53, 0, 25, 58, 63, 58, 31, 31, 31, 31, 25, 26, 49, 63, 63, 63, 25, 0, 58, 63, 58, 63, 54, 58, 63, 49, 18, 49, 54, 63, 54, 58, 58, 0, 58, 58, 63, 54, 30, 63, 63, 58, 63, 63, 63, 54, 63, 63, 58, 0, 58, 47, 38, 40, 63, 58, 40, 43, 47, 47, 58, 58, 58, 58, 58, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
