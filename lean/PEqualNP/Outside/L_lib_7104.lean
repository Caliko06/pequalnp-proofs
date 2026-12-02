import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7104 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2663559199 : Nat) + (3681910606 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2663559199 : Nat) + (3681910606 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2663559199 : Nat) + (3681910606 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2663559199 : Nat) + (3681910606 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([26, 53, 4, 15, 23, 17, 28, 45, 56, 59, 33, 2, 42, 62, 50] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 61, 30, 30, 30, 24, 30, 61, 58, 58, 58, 18, 58, 58, 58, 61, 0, 37, 61, 55, 49, 61, 61, 61, 61, 49, 55, 61, 61, 55, 30, 37, 0, 14, 21, 21, 20, 37, 36, 61, 37, 6, 36, 36, 36, 30, 61, 14, 0, 7, 29, 30, 47, 61, 47, 47, 14, 47, 47, 58, 30, 55, 21, 7, 0, 21, 30, 61, 61, 55, 55, 19, 58, 55, 55, 24, 49, 21, 29, 21, 0, 29, 61, 49, 51, 49, 19, 58, 61, 51, 30, 61, 20, 30, 30, 29, 0, 61, 24, 61, 61, 30, 58, 30, 58, 61, 61, 37, 47, 61, 61, 61, 0, 61, 61, 37, 47, 47, 61, 61, 58, 61, 36, 61, 61, 49, 24, 61, 0, 58, 49, 58, 58, 58, 58, 58, 61, 61, 47, 55, 51, 61, 61, 58, 0, 51, 58, 58, 58, 58, 58, 49, 37, 47, 55, 49, 61, 37, 49, 51, 0, 32, 32, 61, 51, 18, 55, 6, 14, 19, 19, 30, 47, 58, 58, 32, 0, 10, 58, 18, 58, 61, 36, 47, 58, 58, 58, 47, 58, 58, 32, 10, 0, 58, 58, 58, 61, 36, 47, 55, 61, 30, 61, 58, 58, 61, 58, 58, 0, 58, 58, 55, 36, 58, 55, 51, 58, 61, 58, 58, 51, 18, 58, 58, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
