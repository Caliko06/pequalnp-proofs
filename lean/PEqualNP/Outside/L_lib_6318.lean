import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6318 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3863533287 : Nat) + (339421871 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3863533287 : Nat) + (339421871 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3863533287 : Nat) + (339421871 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3863533287 : Nat) + (339421871 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([12, 19, 58, 60, 22, 10, 15, 29, 9, 43, 45, 5, 0, 48] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 28, 62, 44, 28, 8, 13, 28, 13, 47, 44, 13, 8, 56, 28, 0, 59, 63, 23, 27, 27, 27, 27, 59, 63, 23, 18, 50, 62, 59, 0, 62, 62, 42, 63, 63, 59, 59, 63, 63, 56, 56, 44, 63, 62, 0, 62, 62, 63, 61, 61, 63, 61, 61, 56, 56, 28, 23, 62, 62, 0, 18, 23, 28, 28, 63, 63, 23, 20, 54, 8, 27, 42, 62, 18, 0, 11, 28, 11, 42, 47, 13, 8, 56, 13, 27, 63, 63, 23, 11, 0, 13, 13, 47, 47, 13, 13, 63, 28, 27, 63, 61, 28, 28, 13, 0, 13, 63, 61, 21, 28, 61, 13, 27, 59, 61, 28, 11, 13, 13, 0, 11, 13, 13, 8, 57, 47, 59, 59, 63, 63, 42, 47, 63, 11, 0, 47, 47, 42, 59, 44, 63, 63, 61, 63, 47, 47, 61, 13, 47, 0, 13, 44, 61, 13, 23, 63, 61, 23, 13, 13, 21, 13, 47, 13, 0, 4, 36, 8, 18, 56, 56, 20, 8, 13, 28, 8, 42, 44, 4, 0, 16, 56, 50, 56, 56, 54, 56, 63, 61, 57, 59, 61, 36, 16, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
