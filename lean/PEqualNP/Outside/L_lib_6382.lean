import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6382 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1638966035 : Nat) + (2915725121 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1638966035 : Nat) + (2915725121 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1638966035 : Nat) + (2915725121 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1638966035 : Nat) + (2915725121 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([30, 15, 49, 4, 1, 32, 24, 46, 54, 23, 41, 58, 29, 63] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 31, 62, 28, 31, 62, 28, 62, 62, 31, 62, 62, 31, 62, 31, 0, 57, 14, 11, 47, 31, 47, 62, 31, 47, 62, 31, 47, 62, 57, 0, 53, 33, 48, 57, 62, 53, 53, 57, 57, 57, 57, 28, 14, 53, 0, 5, 36, 28, 44, 52, 22, 44, 62, 28, 62, 31, 11, 33, 5, 0, 33, 25, 47, 53, 19, 33, 57, 25, 57, 62, 47, 48, 36, 33, 0, 48, 44, 52, 53, 33, 50, 60, 62, 28, 31, 57, 28, 25, 48, 0, 62, 62, 31, 57, 26, 28, 62, 62, 47, 62, 44, 47, 44, 62, 0, 62, 62, 47, 62, 62, 62, 62, 62, 53, 52, 53, 52, 62, 62, 0, 22, 62, 62, 62, 62, 31, 31, 53, 22, 19, 53, 31, 62, 22, 0, 57, 62, 31, 31, 62, 47, 57, 44, 33, 33, 57, 47, 62, 57, 0, 57, 57, 57, 62, 62, 57, 62, 57, 50, 26, 62, 62, 62, 57, 0, 62, 62, 31, 31, 57, 28, 25, 60, 28, 62, 62, 31, 57, 62, 0, 31, 62, 47, 57, 62, 57, 62, 62, 62, 62, 31, 57, 62, 31, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
