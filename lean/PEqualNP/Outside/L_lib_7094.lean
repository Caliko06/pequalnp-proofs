import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7094 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2375371110 : Nat) + (1975792959 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2375371110 : Nat) + (1975792959 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2375371110 : Nat) + (1975792959 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2375371110 : Nat) + (1975792959 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([11, 14, 20, 31, 55, 1, 35, 2, 26, 8, 42, 62, 61, 36] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 15, 30, 15, 63, 9, 43, 10, 10, 10, 43, 63, 63, 47, 15, 0, 30, 30, 63, 15, 47, 10, 30, 12, 46, 46, 63, 46, 30, 30, 0, 30, 53, 21, 53, 22, 30, 28, 52, 52, 53, 52, 15, 30, 30, 0, 63, 29, 63, 30, 30, 30, 63, 63, 63, 63, 63, 63, 53, 63, 0, 53, 51, 51, 63, 63, 63, 63, 63, 53, 9, 15, 21, 29, 53, 0, 3, 3, 25, 9, 43, 63, 57, 4, 43, 47, 53, 63, 51, 3, 0, 3, 59, 43, 43, 63, 63, 39, 10, 10, 22, 30, 51, 3, 3, 0, 10, 10, 10, 46, 63, 38, 10, 30, 30, 30, 63, 25, 59, 10, 0, 10, 10, 30, 63, 52, 10, 12, 28, 30, 63, 9, 43, 10, 10, 0, 10, 46, 57, 12, 43, 46, 52, 63, 63, 43, 43, 10, 10, 10, 0, 46, 63, 46, 63, 46, 52, 63, 63, 63, 63, 46, 30, 46, 46, 0, 63, 52, 63, 63, 53, 63, 63, 57, 63, 63, 63, 57, 63, 63, 0, 53, 47, 46, 52, 63, 53, 4, 39, 38, 52, 12, 46, 52, 53, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
