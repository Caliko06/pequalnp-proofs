import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7082 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2908429174 : Nat) + (1070275864 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2908429174 : Nat) + (1070275864 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2908429174 : Nat) + (1070275864 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2908429174 : Nat) + (1070275864 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([2, 5, 20, 54, 29, 36, 8, 60, 48, 35, 42, 19, 26, 11] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 7, 18, 50, 30, 38, 10, 62, 50, 34, 34, 18, 18, 10, 7, 0, 21, 53, 21, 37, 13, 53, 53, 39, 47, 23, 30, 15, 18, 21, 0, 52, 28, 52, 28, 52, 52, 53, 62, 23, 30, 30, 50, 53, 52, 0, 63, 52, 62, 62, 52, 50, 62, 50, 62, 63, 30, 21, 28, 63, 0, 53, 28, 28, 53, 63, 63, 25, 30, 25, 38, 37, 52, 52, 53, 0, 32, 52, 52, 39, 46, 53, 62, 47, 10, 13, 28, 62, 28, 32, 0, 28, 32, 41, 10, 25, 10, 10, 62, 53, 52, 62, 28, 52, 28, 0, 52, 63, 62, 63, 62, 63, 50, 53, 52, 52, 53, 52, 32, 52, 0, 50, 50, 50, 50, 50, 34, 39, 53, 50, 63, 39, 41, 63, 50, 0, 34, 3, 50, 3, 34, 47, 62, 62, 63, 46, 10, 62, 50, 34, 0, 50, 10, 10, 18, 23, 23, 50, 25, 53, 25, 63, 50, 3, 50, 0, 18, 3, 18, 30, 30, 62, 30, 62, 10, 62, 50, 50, 10, 18, 0, 10, 10, 15, 30, 63, 25, 47, 10, 63, 50, 3, 10, 3, 10, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
