import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6684 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3618543955 : Nat) + (3209534035 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3618543955 : Nat) + (3209534035 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3618543955 : Nat) + (3209534035 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3618543955 : Nat) + (3209534035 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([54, 6, 11, 21, 31, 1, 41, 48, 51, 25, 26, 8, 44, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 22, 62, 55, 62, 55, 62, 52, 55, 62, 62, 62, 62, 62, 22, 0, 14, 22, 22, 7, 46, 52, 55, 29, 22, 14, 46, 62, 62, 14, 0, 29, 27, 9, 9, 49, 35, 27, 27, 10, 46, 45, 55, 22, 29, 0, 29, 5, 53, 53, 55, 29, 29, 29, 53, 53, 62, 22, 27, 29, 0, 29, 45, 62, 55, 29, 27, 29, 62, 29, 55, 7, 9, 5, 29, 0, 9, 49, 49, 9, 27, 9, 45, 53, 62, 46, 9, 53, 45, 9, 0, 49, 49, 9, 42, 40, 45, 45, 52, 52, 49, 53, 62, 49, 49, 0, 49, 49, 16, 40, 52, 53, 55, 55, 35, 55, 55, 49, 49, 49, 0, 49, 27, 49, 62, 55, 62, 29, 27, 29, 29, 9, 9, 49, 49, 0, 27, 9, 45, 29, 62, 22, 27, 29, 27, 27, 42, 16, 27, 27, 0, 10, 62, 62, 62, 14, 10, 29, 29, 9, 40, 40, 49, 9, 10, 0, 40, 45, 62, 46, 46, 53, 62, 45, 45, 52, 62, 45, 62, 40, 0, 45, 62, 62, 45, 53, 29, 53, 45, 53, 55, 29, 62, 45, 45, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
