import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7308 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3886347529 : Nat) + (508747218 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3886347529 : Nat) + (508747218 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3886347529 : Nat) + (508747218 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3886347529 : Nat) + (508747218 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([3, 0, 18, 33, 24, 57, 58, 21, 30, 13, 40, 39, 54, 60] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 19, 35, 27, 51, 51, 19, 27, 11, 41, 35, 55, 63, 2, 0, 16, 32, 16, 56, 56, 20, 28, 9, 32, 37, 50, 56, 19, 16, 0, 51, 16, 56, 50, 22, 22, 28, 56, 55, 50, 62, 35, 32, 51, 0, 56, 41, 56, 53, 63, 45, 41, 37, 55, 61, 27, 16, 16, 56, 0, 56, 56, 28, 28, 28, 56, 63, 62, 56, 51, 56, 56, 41, 56, 0, 56, 61, 63, 61, 56, 63, 63, 61, 51, 56, 50, 56, 56, 56, 0, 63, 62, 63, 56, 63, 62, 62, 19, 20, 22, 53, 28, 61, 63, 0, 28, 5, 61, 55, 55, 61, 27, 28, 22, 63, 28, 63, 62, 28, 0, 28, 62, 63, 62, 62, 11, 9, 28, 45, 28, 61, 63, 5, 28, 0, 45, 45, 63, 61, 41, 32, 56, 41, 56, 56, 56, 61, 62, 45, 0, 45, 62, 56, 35, 37, 55, 37, 63, 63, 63, 55, 63, 45, 45, 0, 55, 63, 55, 50, 50, 55, 62, 63, 62, 55, 62, 63, 62, 55, 0, 62, 63, 56, 62, 61, 56, 61, 62, 61, 62, 61, 56, 63, 62, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
