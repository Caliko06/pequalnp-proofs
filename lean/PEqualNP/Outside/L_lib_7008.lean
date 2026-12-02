import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7008 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1533646335 : Nat) + (3337069385 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1533646335 : Nat) + (3337069385 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1533646335 : Nat) + (3337069385 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1533646335 : Nat) + (3337069385 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([35, 19, 15, 45, 21, 25, 49, 10, 40, 16, 1, 12, 38, 30, 50, 55] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 51, 43, 43, 51, 59, 51, 43, 43, 51, 33, 46, 39, 59, 51, 51, 51, 0, 31, 61, 23, 17, 51, 26, 59, 18, 17, 31, 51, 31, 51, 51, 43, 31, 0, 13, 31, 31, 61, 14, 46, 31, 13, 14, 46, 31, 59, 39, 43, 61, 13, 0, 61, 61, 61, 46, 44, 61, 37, 44, 46, 61, 61, 61, 51, 23, 31, 61, 0, 29, 17, 31, 61, 20, 17, 29, 52, 31, 52, 23, 59, 17, 31, 61, 29, 0, 17, 26, 56, 17, 17, 29, 61, 31, 59, 61, 51, 51, 61, 61, 17, 17, 0, 59, 56, 17, 33, 61, 52, 61, 51, 51, 43, 26, 14, 46, 31, 26, 59, 0, 42, 26, 11, 14, 46, 26, 42, 59, 43, 59, 46, 44, 61, 56, 56, 42, 0, 56, 33, 44, 46, 60, 56, 61, 51, 18, 31, 61, 20, 17, 17, 26, 56, 0, 17, 20, 52, 26, 18, 52, 33, 17, 13, 37, 17, 17, 33, 11, 33, 17, 0, 13, 39, 31, 51, 51, 46, 31, 14, 44, 29, 29, 61, 14, 44, 20, 13, 0, 46, 14, 60, 61, 39, 51, 46, 46, 52, 61, 52, 46, 46, 52, 39, 46, 0, 46, 34, 39, 59, 31, 31, 61, 31, 31, 61, 26, 60, 26, 31, 14, 46, 0, 26, 31, 51, 51, 59, 61, 52, 59, 51, 42, 56, 18, 51, 60, 34, 26, 0, 51, 51, 51, 39, 61, 23, 61, 51, 59, 61, 52, 51, 61, 39, 31, 51, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
