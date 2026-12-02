import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6940 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3087769180 : Nat) + (2896781205 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3087769180 : Nat) + (2896781205 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3087769180 : Nat) + (2896781205 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3087769180 : Nat) + (2896781205 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([39, 6, 17, 48, 28, 36, 46, 34, 3, 15, 9, 58, 51, 53] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 38, 49, 54, 62, 38, 47, 38, 35, 47, 47, 62, 35, 37, 38, 0, 23, 54, 30, 38, 38, 38, 7, 14, 14, 62, 54, 54, 49, 23, 0, 49, 25, 52, 62, 50, 1, 25, 25, 57, 49, 49, 54, 54, 49, 0, 60, 52, 62, 50, 50, 62, 57, 56, 50, 52, 62, 30, 25, 60, 0, 60, 62, 62, 30, 30, 25, 62, 62, 60, 38, 38, 52, 52, 60, 0, 38, 38, 38, 47, 45, 62, 54, 52, 47, 38, 62, 62, 62, 38, 0, 38, 47, 47, 47, 62, 62, 62, 38, 38, 50, 50, 62, 38, 38, 0, 35, 47, 35, 50, 50, 54, 35, 7, 1, 50, 30, 38, 47, 35, 0, 7, 1, 50, 35, 49, 47, 14, 25, 62, 30, 47, 47, 47, 7, 0, 13, 62, 47, 47, 47, 14, 25, 57, 25, 45, 47, 35, 1, 13, 0, 57, 57, 57, 62, 62, 57, 56, 62, 62, 62, 50, 50, 62, 57, 0, 50, 62, 35, 54, 49, 50, 62, 54, 62, 50, 35, 47, 57, 50, 0, 49, 37, 54, 49, 52, 60, 52, 62, 54, 49, 47, 57, 62, 49, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
