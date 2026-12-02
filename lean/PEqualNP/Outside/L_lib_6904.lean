import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6904 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1639185304 : Nat) + (4156976185 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1639185304 : Nat) + (4156976185 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1639185304 : Nat) + (4156976185 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1639185304 : Nat) + (4156976185 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([32, 37, 4, 49, 16, 8, 29, 23, 35, 15, 30, 42, 50, 56, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 33, 0, 48, 48, 40, 53, 53, 34, 47, 52, 40, 48, 48, 59, 33, 0, 5, 53, 53, 44, 53, 53, 39, 47, 53, 47, 53, 53, 53, 0, 5, 0, 53, 0, 0, 28, 22, 39, 6, 28, 44, 52, 52, 53, 48, 53, 53, 0, 48, 48, 53, 53, 51, 59, 59, 59, 51, 48, 59, 48, 53, 0, 48, 0, 0, 28, 22, 51, 31, 28, 48, 48, 48, 59, 40, 44, 0, 48, 0, 0, 28, 31, 41, 10, 28, 40, 48, 40, 59, 53, 53, 28, 53, 28, 28, 0, 31, 59, 31, 31, 59, 59, 28, 31, 53, 53, 22, 53, 22, 31, 31, 0, 51, 31, 31, 59, 51, 59, 31, 34, 39, 39, 51, 51, 41, 59, 51, 0, 47, 59, 34, 51, 59, 59, 47, 47, 6, 59, 31, 10, 31, 31, 47, 0, 31, 47, 59, 59, 47, 52, 53, 28, 59, 28, 28, 31, 31, 59, 31, 0, 26, 26, 28, 31, 40, 47, 44, 59, 48, 40, 59, 59, 34, 47, 26, 0, 34, 40, 59, 48, 53, 52, 51, 48, 48, 59, 51, 51, 59, 26, 34, 0, 48, 59, 48, 53, 52, 48, 48, 40, 28, 59, 59, 59, 28, 40, 48, 0, 59, 59, 53, 53, 59, 59, 59, 31, 31, 59, 47, 31, 59, 59, 59, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
