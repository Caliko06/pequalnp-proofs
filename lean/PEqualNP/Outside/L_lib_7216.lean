import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7216 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1066852680 : Nat) + (3649558433 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1066852680 : Nat) + (3649558433 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1066852680 : Nat) + (3649558433 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1066852680 : Nat) + (3649558433 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([3, 6, 20, 23, 37, 41, 8, 32, 49, 50, 59, 26, 29, 42, 15, 60] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 7, 22, 19, 35, 43, 11, 35, 51, 51, 51, 19, 31, 43, 11, 61, 7, 0, 22, 22, 38, 45, 12, 38, 54, 54, 58, 30, 31, 38, 7, 54, 22, 22, 0, 22, 53, 61, 16, 52, 53, 54, 61, 30, 21, 58, 31, 52, 19, 22, 22, 0, 53, 61, 31, 54, 53, 54, 51, 31, 31, 58, 31, 61, 35, 38, 53, 53, 0, 45, 45, 36, 53, 54, 61, 61, 61, 45, 45, 61, 43, 45, 61, 61, 45, 0, 9, 33, 57, 58, 57, 58, 61, 43, 45, 61, 11, 12, 16, 31, 45, 9, 0, 0, 57, 58, 58, 10, 12, 10, 12, 12, 35, 38, 52, 54, 36, 33, 0, 0, 33, 34, 58, 58, 61, 34, 45, 52, 51, 54, 53, 53, 53, 57, 57, 33, 0, 51, 57, 58, 61, 58, 61, 61, 51, 54, 54, 54, 54, 58, 58, 34, 51, 0, 58, 58, 61, 58, 58, 58, 51, 58, 61, 51, 61, 57, 58, 58, 57, 58, 0, 58, 61, 58, 43, 61, 19, 30, 30, 31, 61, 58, 10, 58, 58, 58, 58, 0, 31, 58, 31, 58, 31, 31, 21, 31, 61, 61, 12, 61, 61, 61, 61, 31, 0, 61, 31, 61, 43, 38, 58, 58, 45, 43, 10, 34, 58, 58, 58, 58, 61, 0, 43, 58, 11, 7, 31, 31, 45, 45, 12, 45, 61, 58, 43, 31, 31, 43, 0, 61, 61, 54, 52, 61, 61, 61, 12, 52, 61, 58, 61, 58, 61, 58, 61, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
