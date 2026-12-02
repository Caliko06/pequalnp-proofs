import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6592 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((703297435 : Nat) + (2556159389 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((703297435 : Nat) + (2556159389 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((703297435 : Nat) + (2556159389 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((703297435 : Nat) + (2556159389 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([60, 54, 29, 45, 63, 27, 23, 39, 49, 24, 1, 36, 34, 46, 12] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 61, 61, 62, 62, 62, 62, 61, 56, 61, 44, 62, 62, 44, 62, 0, 62, 62, 62, 62, 55, 55, 55, 62, 55, 38, 50, 62, 62, 61, 62, 0, 61, 61, 31, 31, 61, 61, 28, 25, 61, 62, 62, 28, 61, 62, 61, 0, 61, 61, 61, 37, 61, 61, 41, 44, 44, 44, 44, 62, 62, 61, 61, 0, 31, 55, 55, 61, 62, 61, 62, 62, 62, 62, 62, 62, 31, 61, 31, 0, 31, 55, 57, 26, 25, 62, 58, 62, 31, 62, 55, 31, 61, 55, 31, 0, 55, 55, 31, 5, 55, 55, 62, 31, 62, 55, 61, 37, 55, 55, 55, 0, 55, 62, 37, 38, 38, 38, 44, 61, 55, 61, 61, 61, 57, 55, 55, 0, 57, 33, 53, 50, 62, 61, 56, 62, 28, 61, 62, 26, 31, 62, 57, 0, 25, 56, 58, 62, 28, 61, 55, 25, 41, 61, 25, 5, 37, 33, 25, 0, 37, 33, 44, 5, 44, 38, 61, 44, 62, 62, 55, 38, 53, 56, 37, 0, 38, 44, 44, 62, 50, 62, 44, 62, 58, 55, 38, 50, 58, 33, 38, 0, 38, 44, 62, 62, 62, 44, 62, 62, 62, 38, 62, 62, 44, 44, 38, 0, 44, 44, 62, 28, 44, 62, 31, 31, 44, 61, 28, 5, 44, 44, 44, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
