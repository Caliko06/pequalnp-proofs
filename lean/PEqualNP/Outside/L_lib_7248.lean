import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7248 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3945615102 : Nat) + (2979254104 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3945615102 : Nat) + (2979254104 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3945615102 : Nat) + (2979254104 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3945615102 : Nat) + (2979254104 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([49, 55, 21, 30, 61, 52, 16, 4, 1, 35, 25, 19, 40, 10, 47] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 53, 53, 62, 57, 53, 17, 53, 33, 51, 57, 51, 57, 59, 59, 53, 0, 53, 62, 53, 54, 54, 54, 53, 51, 59, 51, 62, 62, 39, 53, 53, 0, 28, 53, 53, 20, 20, 17, 53, 17, 23, 57, 28, 53, 62, 62, 28, 0, 62, 62, 28, 28, 28, 62, 28, 26, 62, 26, 62, 57, 53, 53, 62, 0, 53, 57, 53, 57, 59, 57, 59, 57, 62, 45, 53, 54, 53, 62, 53, 0, 20, 20, 53, 54, 57, 54, 44, 62, 62, 17, 54, 20, 28, 57, 20, 0, 20, 17, 51, 17, 17, 32, 26, 62, 53, 54, 20, 28, 53, 20, 20, 0, 0, 39, 28, 23, 44, 12, 45, 33, 53, 17, 28, 57, 53, 17, 0, 0, 33, 17, 17, 33, 8, 45, 51, 51, 53, 62, 59, 54, 51, 39, 33, 0, 59, 51, 34, 34, 39, 57, 59, 17, 28, 57, 57, 17, 28, 17, 59, 0, 17, 57, 26, 59, 51, 51, 23, 26, 59, 54, 17, 23, 17, 51, 17, 0, 59, 26, 59, 57, 62, 57, 62, 57, 44, 32, 44, 33, 34, 57, 59, 0, 8, 45, 59, 62, 28, 26, 62, 62, 26, 12, 8, 34, 26, 26, 8, 0, 15, 59, 39, 53, 62, 45, 62, 62, 45, 45, 39, 59, 59, 45, 15, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
