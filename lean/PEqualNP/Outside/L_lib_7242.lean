import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7242 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2953368741 : Nat) + (4193133691 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2953368741 : Nat) + (4193133691 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2953368741 : Nat) + (4193133691 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2953368741 : Nat) + (4193133691 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([19, 42, 2, 56, 5, 12, 15, 32, 35, 38, 50, 59, 29, 62, 45] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 18, 58, 23, 30, 27, 48, 3, 39, 18, 27, 27, 58, 57, 58, 0, 34, 58, 47, 46, 47, 40, 43, 46, 58, 58, 58, 58, 47, 18, 34, 0, 58, 6, 8, 11, 34, 34, 34, 34, 58, 30, 58, 47, 58, 58, 58, 0, 57, 44, 58, 48, 58, 58, 58, 58, 57, 58, 57, 23, 47, 6, 57, 0, 13, 13, 4, 39, 39, 52, 57, 21, 52, 13, 30, 46, 8, 44, 13, 0, 13, 44, 47, 46, 58, 58, 13, 46, 44, 27, 47, 11, 58, 13, 13, 0, 47, 47, 47, 58, 47, 13, 47, 47, 48, 40, 34, 48, 4, 44, 47, 0, 34, 34, 48, 58, 57, 58, 44, 3, 43, 34, 58, 39, 47, 47, 34, 0, 39, 34, 43, 57, 58, 47, 39, 46, 34, 58, 39, 46, 47, 34, 39, 0, 34, 58, 52, 46, 47, 18, 58, 34, 58, 52, 58, 58, 48, 34, 34, 0, 58, 58, 58, 58, 27, 58, 58, 58, 57, 58, 47, 58, 43, 58, 58, 0, 57, 58, 57, 27, 58, 30, 57, 21, 13, 13, 57, 57, 52, 58, 57, 0, 30, 13, 58, 58, 58, 58, 52, 46, 47, 58, 58, 46, 58, 58, 30, 0, 47, 57, 47, 47, 57, 13, 44, 47, 44, 47, 47, 58, 57, 13, 47, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
