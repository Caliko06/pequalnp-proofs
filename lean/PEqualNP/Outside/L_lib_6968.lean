import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6968 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3483073417 : Nat) + (323360311 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3483073417 : Nat) + (323360311 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3483073417 : Nat) + (323360311 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3483073417 : Nat) + (323360311 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([20, 42, 50, 14, 13, 0, 37, 44, 56, 41, 17, 11, 26, 7] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 52, 28, 29, 4, 53, 52, 52, 61, 21, 29, 28, 22, 62, 0, 58, 46, 47, 40, 47, 46, 58, 43, 59, 43, 58, 47, 52, 58, 0, 62, 63, 48, 55, 62, 58, 59, 51, 59, 58, 55, 28, 46, 62, 0, 15, 10, 47, 46, 62, 47, 29, 15, 10, 15, 29, 47, 63, 15, 0, 5, 45, 45, 61, 45, 29, 15, 29, 15, 4, 40, 48, 10, 5, 0, 5, 40, 48, 40, 1, 10, 18, 6, 53, 47, 55, 47, 45, 5, 0, 45, 61, 45, 53, 47, 63, 39, 52, 46, 62, 46, 45, 40, 45, 0, 40, 45, 61, 47, 62, 47, 52, 58, 58, 62, 61, 48, 61, 40, 0, 40, 48, 59, 58, 63, 61, 43, 59, 47, 45, 40, 45, 45, 40, 0, 1, 43, 59, 47, 21, 59, 51, 29, 29, 1, 53, 61, 48, 1, 0, 1, 18, 21, 29, 43, 59, 15, 15, 10, 47, 47, 59, 43, 1, 0, 10, 15, 28, 58, 58, 10, 29, 18, 63, 62, 58, 59, 18, 10, 0, 22, 22, 47, 55, 15, 15, 6, 39, 47, 63, 47, 21, 15, 22, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
