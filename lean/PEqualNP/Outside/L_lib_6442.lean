import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6442 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1502330633 : Nat) + (2387676526 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1502330633 : Nat) + (2387676526 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1502330633 : Nat) + (2387676526 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1502330633 : Nat) + (2387676526 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([23, 17, 30, 37, 48, 54, 57, 63, 0, 40, 58, 34, 3, 12, 15] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 21, 31, 55, 55, 55, 61, 55, 22, 62, 62, 55, 7, 31, 31, 21, 0, 31, 53, 49, 55, 49, 61, 1, 56, 56, 51, 1, 29, 31, 31, 31, 0, 62, 62, 62, 62, 62, 26, 62, 62, 62, 31, 14, 31, 55, 53, 62, 0, 53, 55, 61, 61, 36, 45, 62, 39, 39, 45, 47, 55, 49, 62, 53, 0, 50, 56, 62, 32, 56, 56, 50, 51, 60, 62, 55, 55, 62, 55, 50, 0, 62, 62, 50, 62, 62, 50, 55, 62, 62, 61, 49, 62, 61, 56, 62, 0, 61, 56, 56, 56, 56, 51, 61, 61, 55, 61, 62, 61, 62, 62, 61, 0, 62, 62, 62, 62, 55, 62, 47, 22, 1, 26, 36, 32, 50, 56, 62, 0, 32, 56, 32, 2, 4, 14, 62, 56, 62, 45, 56, 62, 56, 62, 32, 0, 56, 32, 41, 44, 47, 62, 56, 62, 62, 56, 62, 56, 62, 56, 56, 0, 50, 51, 62, 62, 55, 51, 62, 39, 50, 50, 56, 62, 32, 32, 50, 0, 2, 46, 47, 7, 1, 31, 39, 51, 55, 51, 55, 2, 41, 51, 2, 0, 14, 7, 31, 29, 14, 45, 60, 62, 61, 62, 4, 44, 62, 46, 14, 0, 14, 31, 31, 31, 47, 62, 62, 61, 47, 14, 47, 62, 47, 7, 14, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
