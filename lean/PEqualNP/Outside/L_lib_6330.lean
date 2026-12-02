import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6330 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3569889041 : Nat) + (4215391811 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3569889041 : Nat) + (4215391811 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3569889041 : Nat) + (4215391811 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3569889041 : Nat) + (4215391811 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([4, 13, 19, 8, 26, 42, 32, 41, 38, 28, 47, 22, 56, 59] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 12, 21, 12, 24, 44, 36, 45, 36, 20, 45, 20, 52, 58, 12, 0, 29, 12, 29, 45, 45, 45, 45, 29, 45, 29, 45, 45, 21, 29, 0, 27, 27, 58, 51, 51, 55, 29, 55, 18, 58, 51, 12, 12, 27, 0, 24, 40, 40, 40, 44, 24, 45, 24, 40, 58, 24, 29, 27, 24, 0, 58, 58, 58, 58, 24, 58, 18, 58, 58, 44, 45, 58, 40, 58, 0, 40, 43, 34, 58, 43, 58, 58, 58, 36, 45, 51, 40, 58, 40, 0, 40, 36, 52, 45, 52, 40, 58, 45, 45, 51, 40, 58, 43, 40, 0, 45, 45, 45, 58, 40, 43, 36, 45, 55, 44, 58, 34, 36, 45, 0, 52, 39, 6, 58, 58, 20, 29, 29, 24, 24, 58, 52, 45, 52, 0, 45, 20, 24, 58, 45, 45, 55, 45, 58, 43, 45, 45, 39, 45, 0, 55, 58, 43, 20, 29, 18, 24, 18, 58, 52, 58, 6, 20, 55, 0, 58, 58, 52, 45, 58, 40, 58, 58, 40, 40, 58, 24, 58, 58, 0, 58, 58, 45, 51, 58, 58, 58, 58, 43, 58, 58, 43, 58, 58, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
