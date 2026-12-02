import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7088 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4205169113 : Nat) + (2135148892 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4205169113 : Nat) + (2135148892 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4205169113 : Nat) + (2135148892 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4205169113 : Nat) + (2135148892 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([18, 0, 40, 34, 36, 48, 54, 58, 61, 21, 30, 7, 27, 47] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 2, 50, 50, 52, 50, 50, 50, 63, 22, 26, 22, 26, 63, 2, 0, 32, 32, 32, 32, 52, 50, 53, 20, 26, 5, 26, 45, 50, 32, 0, 42, 44, 32, 52, 42, 45, 53, 44, 45, 42, 45, 50, 32, 42, 0, 32, 50, 50, 50, 63, 55, 50, 39, 51, 42, 52, 32, 44, 32, 0, 52, 52, 52, 53, 53, 52, 39, 63, 45, 50, 32, 32, 50, 52, 0, 52, 50, 53, 53, 52, 55, 51, 63, 50, 52, 52, 50, 52, 52, 0, 50, 63, 55, 22, 55, 63, 63, 50, 50, 42, 50, 52, 50, 50, 0, 63, 63, 26, 63, 26, 63, 63, 53, 45, 63, 53, 53, 63, 63, 0, 53, 63, 63, 63, 63, 22, 20, 53, 55, 53, 53, 55, 63, 53, 0, 22, 5, 19, 63, 26, 26, 44, 50, 52, 52, 22, 26, 63, 22, 0, 22, 26, 63, 22, 5, 45, 39, 39, 55, 55, 63, 63, 5, 22, 0, 19, 39, 26, 26, 42, 51, 63, 51, 63, 26, 63, 19, 26, 19, 0, 63, 63, 45, 45, 42, 45, 63, 63, 63, 63, 63, 63, 39, 63, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
