import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6862 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3731479344 : Nat) + (3926540342 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3731479344 : Nat) + (3926540342 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3731479344 : Nat) + (3926540342 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3731479344 : Nat) + (3926540342 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([16, 34, 21, 22, 8, 28, 46, 33, 4, 26, 15, 19, 25, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 50, 20, 20, 24, 24, 60, 48, 20, 24, 29, 18, 24, 60, 50, 0, 55, 54, 42, 60, 42, 35, 38, 58, 47, 50, 58, 60, 20, 55, 0, 23, 29, 29, 60, 53, 20, 29, 29, 23, 29, 53, 20, 54, 23, 0, 24, 20, 54, 55, 20, 18, 23, 23, 29, 60, 24, 42, 29, 24, 0, 24, 44, 41, 0, 24, 13, 24, 24, 60, 24, 60, 29, 20, 24, 0, 60, 60, 20, 24, 29, 29, 29, 60, 60, 42, 60, 54, 44, 60, 0, 47, 44, 58, 47, 58, 60, 60, 48, 35, 53, 55, 41, 60, 47, 0, 32, 58, 47, 35, 41, 53, 20, 38, 20, 20, 0, 20, 44, 32, 0, 24, 13, 23, 29, 60, 24, 58, 29, 18, 24, 24, 58, 58, 24, 0, 10, 18, 24, 60, 29, 47, 29, 23, 13, 29, 47, 47, 13, 10, 0, 23, 29, 47, 18, 50, 23, 23, 24, 29, 58, 35, 23, 18, 23, 0, 17, 55, 24, 58, 29, 29, 24, 29, 60, 41, 29, 24, 29, 17, 0, 29, 60, 60, 53, 60, 60, 60, 60, 53, 60, 60, 47, 55, 29, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
