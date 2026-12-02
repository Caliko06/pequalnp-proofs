import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7174 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3771972329 : Nat) + (3356569565 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3771972329 : Nat) + (3356569565 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3771972329 : Nat) + (3356569565 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3771972329 : Nat) + (3356569565 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([12, 17, 0, 5, 29, 20, 23, 62, 59, 36, 39, 40, 11, 45] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 28, 8, 4, 28, 28, 28, 60, 61, 44, 47, 44, 14, 44, 28, 0, 1, 21, 25, 21, 21, 61, 57, 53, 55, 57, 27, 61, 8, 1, 0, 4, 28, 4, 21, 60, 58, 4, 37, 8, 10, 44, 4, 21, 4, 0, 21, 21, 21, 61, 61, 37, 37, 44, 1, 37, 28, 25, 28, 21, 0, 28, 21, 61, 61, 61, 61, 61, 27, 61, 28, 21, 4, 21, 28, 0, 21, 60, 61, 4, 55, 60, 28, 61, 28, 21, 21, 21, 21, 21, 0, 55, 55, 55, 55, 61, 27, 61, 60, 61, 60, 61, 61, 60, 55, 0, 58, 60, 55, 60, 58, 61, 61, 57, 58, 61, 61, 61, 55, 58, 0, 61, 55, 58, 27, 61, 44, 53, 4, 37, 61, 4, 55, 60, 61, 0, 37, 44, 47, 44, 47, 55, 37, 37, 61, 55, 55, 55, 55, 37, 0, 47, 47, 47, 44, 57, 8, 44, 61, 60, 61, 60, 58, 44, 47, 0, 10, 44, 14, 27, 10, 1, 27, 28, 27, 58, 27, 47, 47, 10, 0, 47, 44, 61, 44, 37, 61, 61, 61, 61, 61, 44, 47, 44, 47, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
