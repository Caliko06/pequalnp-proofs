import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6420 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3192388838 : Nat) + (1864270394 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3192388838 : Nat) + (1864270394 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3192388838 : Nat) + (1864270394 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3192388838 : Nat) + (1864270394 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([47, 52, 62, 16, 22, 56, 41, 35, 50, 1, 7, 10, 12, 61, 31] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 63, 63, 63, 63, 45, 43, 63, 45, 39, 46, 46, 63, 63, 63, 0, 60, 48, 54, 60, 60, 55, 54, 53, 55, 60, 60, 60, 63, 63, 60, 0, 60, 54, 60, 63, 63, 54, 63, 63, 46, 60, 63, 63, 63, 48, 60, 0, 20, 48, 48, 48, 48, 0, 23, 24, 24, 60, 30, 63, 54, 54, 20, 0, 60, 63, 55, 54, 23, 23, 30, 30, 63, 30, 63, 60, 60, 48, 60, 0, 40, 48, 48, 48, 63, 42, 60, 60, 63, 45, 60, 63, 48, 63, 40, 0, 43, 48, 9, 45, 43, 45, 45, 63, 43, 55, 63, 48, 55, 48, 43, 0, 34, 3, 39, 43, 46, 63, 63, 63, 54, 54, 48, 54, 48, 48, 34, 0, 48, 55, 42, 60, 63, 63, 45, 53, 63, 0, 23, 48, 9, 3, 48, 0, 3, 9, 9, 53, 23, 39, 55, 63, 23, 23, 63, 45, 39, 55, 3, 0, 3, 4, 63, 23, 46, 60, 46, 24, 30, 42, 43, 43, 42, 9, 3, 0, 8, 63, 30, 46, 60, 60, 24, 30, 60, 45, 46, 60, 9, 4, 8, 0, 60, 30, 63, 60, 63, 60, 63, 60, 45, 63, 63, 53, 63, 63, 60, 0, 63, 63, 63, 63, 30, 30, 63, 63, 63, 63, 23, 23, 30, 30, 63, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
