import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7202 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3192782500 : Nat) + (130997121 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3192782500 : Nat) + (130997121 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3192782500 : Nat) + (130997121 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3192782500 : Nat) + (130997121 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([16, 32, 2, 22, 58, 19, 49, 55, 5, 28, 44, 47, 31, 41] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 48, 0, 20, 48, 17, 48, 53, 21, 24, 60, 63, 30, 48, 48, 0, 34, 52, 48, 48, 48, 53, 37, 60, 36, 45, 63, 33, 0, 34, 0, 6, 42, 3, 48, 38, 6, 30, 42, 42, 30, 42, 20, 52, 6, 0, 62, 23, 53, 23, 23, 30, 62, 63, 30, 63, 48, 48, 42, 62, 0, 59, 59, 63, 63, 62, 62, 63, 63, 59, 17, 48, 3, 23, 59, 0, 17, 23, 23, 30, 63, 63, 23, 59, 48, 48, 48, 53, 59, 17, 0, 53, 53, 61, 61, 63, 63, 33, 53, 53, 38, 23, 63, 23, 53, 0, 53, 63, 63, 63, 63, 63, 21, 37, 6, 23, 63, 23, 53, 53, 0, 21, 45, 45, 23, 45, 24, 60, 30, 30, 62, 30, 61, 63, 21, 0, 60, 63, 30, 61, 60, 36, 42, 62, 62, 63, 61, 63, 45, 60, 0, 45, 63, 45, 63, 45, 42, 63, 63, 63, 63, 63, 45, 63, 45, 0, 63, 45, 30, 63, 30, 30, 63, 23, 63, 63, 23, 30, 63, 63, 0, 63, 48, 33, 42, 63, 59, 59, 33, 63, 45, 61, 45, 45, 63, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
