import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7010 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1952976103 : Nat) + (1445853409 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1952976103 : Nat) + (1445853409 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1952976103 : Nat) + (1445853409 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1952976103 : Nat) + (1445853409 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([57, 19, 1, 32, 50, 2, 11, 22, 26, 53, 29, 7, 60, 45] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 59, 49, 56, 59, 59, 59, 63, 59, 61, 61, 63, 61, 61, 59, 0, 17, 49, 18, 18, 27, 23, 27, 55, 31, 23, 63, 63, 49, 17, 0, 33, 49, 3, 9, 23, 27, 49, 25, 3, 61, 41, 56, 49, 33, 0, 34, 34, 42, 54, 56, 52, 61, 36, 56, 41, 59, 18, 49, 34, 0, 34, 59, 54, 18, 55, 63, 55, 56, 63, 59, 18, 3, 34, 34, 0, 3, 18, 18, 55, 31, 3, 56, 42, 59, 27, 9, 42, 59, 3, 0, 31, 27, 63, 31, 15, 63, 41, 63, 23, 23, 54, 54, 18, 31, 0, 18, 55, 31, 23, 54, 63, 59, 27, 27, 56, 18, 18, 27, 18, 0, 63, 31, 31, 56, 63, 61, 55, 49, 52, 55, 55, 63, 55, 63, 0, 61, 55, 61, 61, 61, 31, 25, 61, 63, 31, 31, 31, 31, 61, 0, 31, 61, 61, 63, 23, 3, 36, 55, 3, 15, 23, 31, 55, 31, 0, 63, 15, 61, 63, 61, 56, 56, 56, 63, 54, 56, 61, 61, 63, 0, 61, 61, 63, 41, 41, 63, 42, 41, 63, 63, 61, 61, 15, 61, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
