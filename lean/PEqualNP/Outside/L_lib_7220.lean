import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7220 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1127833594 : Nat) + (3455325742 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1127833594 : Nat) + (3455325742 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1127833594 : Nat) + (3455325742 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1127833594 : Nat) + (3455325742 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([19, 44, 16, 56, 25, 11, 41, 35, 42, 30, 59, 37, 4, 52] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 61, 18, 57, 27, 27, 57, 51, 51, 31, 51, 51, 23, 51, 61, 0, 60, 60, 61, 47, 45, 47, 46, 60, 61, 45, 36, 60, 18, 60, 0, 48, 17, 27, 57, 51, 48, 28, 57, 49, 0, 48, 57, 60, 48, 0, 57, 57, 57, 57, 40, 60, 57, 61, 60, 60, 27, 61, 17, 57, 0, 27, 57, 57, 57, 31, 57, 61, 29, 61, 27, 47, 27, 57, 27, 0, 43, 43, 43, 31, 43, 47, 15, 61, 57, 45, 57, 57, 57, 43, 0, 43, 43, 61, 57, 45, 45, 61, 51, 47, 51, 57, 57, 43, 43, 0, 43, 51, 51, 39, 39, 51, 51, 46, 48, 40, 57, 43, 43, 43, 0, 46, 43, 47, 46, 60, 31, 60, 28, 60, 31, 31, 61, 51, 46, 0, 31, 61, 28, 60, 51, 61, 57, 57, 57, 43, 57, 51, 43, 31, 0, 61, 61, 61, 51, 45, 49, 61, 61, 47, 45, 39, 47, 61, 61, 0, 36, 36, 23, 36, 0, 60, 29, 15, 45, 39, 46, 28, 61, 36, 0, 36, 51, 60, 48, 60, 61, 61, 61, 51, 60, 60, 61, 36, 36, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
