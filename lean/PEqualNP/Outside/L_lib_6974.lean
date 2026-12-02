import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6974 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((216436718 : Nat) + (3672455257 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((216436718 : Nat) + (3672455257 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((216436718 : Nat) + (3672455257 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((216436718 : Nat) + (3672455257 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([45, 57, 60, 32, 63, 38, 50, 53, 17, 35, 15, 2, 27, 8] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 61, 61, 41, 61, 47, 61, 61, 61, 47, 47, 47, 61, 41, 61, 0, 61, 56, 61, 61, 58, 61, 49, 51, 61, 58, 25, 56, 61, 61, 0, 56, 61, 52, 58, 61, 61, 61, 61, 58, 61, 56, 41, 56, 56, 0, 61, 34, 34, 52, 49, 34, 47, 34, 58, 40, 61, 61, 61, 61, 0, 47, 58, 61, 61, 51, 47, 58, 31, 61, 47, 61, 52, 34, 47, 0, 34, 52, 52, 39, 47, 34, 58, 46, 61, 58, 58, 34, 58, 34, 0, 52, 51, 51, 58, 34, 58, 58, 61, 61, 61, 52, 61, 52, 52, 0, 49, 51, 61, 52, 61, 61, 61, 49, 61, 49, 61, 52, 51, 49, 0, 51, 31, 19, 25, 25, 47, 51, 61, 34, 51, 39, 51, 51, 51, 0, 47, 34, 51, 42, 47, 61, 61, 47, 47, 47, 58, 61, 31, 47, 0, 14, 31, 14, 47, 58, 58, 34, 58, 34, 34, 52, 19, 34, 14, 0, 19, 0, 61, 25, 61, 58, 31, 58, 58, 61, 25, 51, 31, 19, 0, 25, 41, 56, 56, 40, 61, 46, 58, 61, 25, 42, 14, 0, 25, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
