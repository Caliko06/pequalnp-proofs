import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7078 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((276327994 : Nat) + (3487762429 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((276327994 : Nat) + (3487762429 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((276327994 : Nat) + (3487762429 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((276327994 : Nat) + (3487762429 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([14, 19, 28, 22, 11, 13, 21, 35, 36, 55, 41, 42, 59, 48] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 31, 30, 30, 15, 15, 31, 47, 46, 47, 47, 46, 47, 60, 31, 0, 31, 23, 27, 31, 23, 51, 52, 51, 51, 51, 51, 51, 30, 31, 0, 30, 31, 29, 29, 61, 60, 61, 61, 60, 61, 60, 30, 23, 30, 0, 31, 31, 23, 51, 52, 23, 61, 50, 51, 52, 15, 27, 31, 31, 0, 15, 31, 43, 47, 51, 43, 43, 43, 51, 15, 31, 29, 31, 15, 0, 29, 47, 45, 61, 45, 47, 61, 61, 31, 23, 29, 23, 31, 29, 0, 51, 52, 23, 61, 61, 61, 52, 47, 51, 61, 51, 43, 47, 51, 0, 33, 51, 43, 43, 51, 51, 46, 52, 60, 52, 47, 45, 52, 33, 0, 52, 45, 46, 61, 52, 47, 51, 61, 23, 51, 61, 23, 51, 52, 0, 61, 51, 51, 52, 47, 51, 61, 61, 43, 45, 61, 43, 45, 61, 0, 43, 43, 33, 46, 51, 60, 50, 43, 47, 61, 43, 46, 51, 43, 0, 43, 50, 47, 51, 61, 51, 43, 61, 61, 51, 61, 51, 43, 43, 0, 51, 60, 51, 60, 52, 51, 61, 52, 51, 52, 52, 33, 50, 51, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
