import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7306 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4142429979 : Nat) + (3966349250 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4142429979 : Nat) + (3966349250 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4142429979 : Nat) + (3966349250 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4142429979 : Nat) + (3966349250 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([48, 3, 51, 33, 25, 39, 53, 45, 0, 40, 58, 14, 54, 23] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 50, 50, 49, 57, 55, 52, 60, 32, 56, 56, 60, 52, 55, 50, 0, 35, 35, 27, 35, 55, 37, 2, 35, 50, 15, 55, 7, 50, 35, 0, 49, 57, 55, 55, 57, 50, 57, 50, 55, 55, 55, 49, 35, 49, 0, 57, 37, 49, 37, 32, 32, 57, 46, 55, 55, 57, 27, 57, 57, 0, 57, 57, 57, 24, 57, 57, 27, 60, 27, 55, 35, 55, 37, 57, 0, 55, 37, 37, 46, 55, 46, 55, 55, 52, 55, 55, 49, 57, 55, 0, 37, 52, 60, 60, 60, 55, 55, 60, 37, 57, 37, 57, 37, 37, 0, 44, 44, 60, 46, 60, 55, 32, 2, 50, 32, 24, 37, 52, 44, 0, 32, 56, 6, 52, 20, 56, 35, 57, 32, 57, 46, 60, 44, 32, 0, 56, 46, 60, 60, 56, 50, 50, 57, 57, 55, 60, 60, 56, 56, 0, 46, 50, 55, 60, 15, 55, 46, 27, 46, 60, 46, 6, 46, 46, 0, 46, 15, 52, 55, 55, 55, 60, 55, 55, 60, 52, 60, 50, 46, 0, 55, 55, 7, 55, 55, 27, 55, 55, 55, 20, 60, 55, 15, 55, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
