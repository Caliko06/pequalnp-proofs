import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7066 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((451776893 : Nat) + (1413417315 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((451776893 : Nat) + (1413417315 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((451776893 : Nat) + (1413417315 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((451776893 : Nat) + (1413417315 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([15, 43, 25, 38, 28, 62, 3, 22, 4, 40, 16, 51, 52, 33, 21] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 47, 31, 47, 31, 63, 11, 31, 14, 47, 31, 63, 63, 47, 31, 47, 0, 59, 47, 63, 63, 35, 63, 47, 42, 59, 59, 63, 41, 63, 31, 59, 0, 63, 29, 63, 17, 31, 29, 57, 24, 59, 61, 57, 29, 47, 47, 63, 0, 54, 54, 39, 54, 36, 46, 54, 55, 54, 39, 55, 31, 63, 29, 54, 0, 30, 31, 30, 20, 56, 24, 63, 20, 61, 29, 63, 63, 63, 54, 30, 0, 63, 54, 54, 56, 56, 63, 54, 63, 63, 11, 35, 17, 39, 31, 63, 0, 7, 7, 42, 17, 35, 55, 35, 17, 31, 63, 31, 54, 30, 54, 7, 0, 20, 56, 20, 55, 54, 55, 20, 14, 47, 29, 36, 20, 54, 7, 20, 0, 44, 20, 55, 36, 36, 20, 47, 42, 57, 46, 56, 56, 42, 56, 44, 0, 56, 59, 56, 41, 61, 31, 59, 24, 54, 24, 56, 17, 20, 20, 56, 0, 17, 20, 17, 20, 63, 59, 59, 55, 63, 63, 35, 55, 55, 59, 17, 0, 55, 35, 55, 63, 63, 61, 54, 20, 54, 55, 54, 36, 56, 20, 55, 0, 36, 20, 47, 41, 57, 39, 61, 63, 35, 55, 36, 41, 17, 35, 36, 0, 17, 31, 63, 29, 55, 29, 63, 17, 20, 20, 61, 20, 55, 20, 17, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
