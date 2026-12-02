import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6958 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((92715122 : Nat) + (3980901072 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((92715122 : Nat) + (3980901072 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((92715122 : Nat) + (3980901072 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((92715122 : Nat) + (3980901072 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([23, 17, 39, 6, 5, 44, 41, 11, 61, 59, 54, 48, 24, 18] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 21, 55, 22, 21, 60, 57, 31, 55, 55, 55, 55, 31, 22, 21, 0, 55, 22, 21, 60, 57, 27, 57, 57, 55, 16, 25, 19, 55, 55, 0, 7, 37, 46, 37, 35, 55, 55, 55, 55, 60, 55, 22, 22, 7, 0, 7, 46, 46, 14, 60, 55, 22, 52, 30, 22, 21, 21, 37, 7, 0, 37, 37, 9, 53, 57, 55, 53, 29, 22, 60, 60, 46, 46, 37, 0, 40, 46, 60, 60, 60, 60, 60, 60, 57, 57, 37, 46, 37, 40, 0, 9, 57, 57, 60, 57, 57, 57, 31, 27, 35, 14, 9, 46, 9, 0, 57, 27, 55, 57, 27, 27, 55, 57, 55, 60, 53, 60, 57, 57, 0, 57, 60, 60, 60, 60, 55, 57, 55, 55, 57, 60, 57, 27, 57, 0, 55, 57, 57, 51, 55, 55, 55, 22, 55, 60, 60, 55, 60, 55, 0, 52, 60, 22, 55, 16, 55, 52, 53, 60, 57, 57, 60, 57, 52, 0, 16, 16, 31, 25, 60, 30, 29, 60, 57, 27, 60, 57, 60, 16, 0, 16, 22, 19, 55, 22, 22, 60, 57, 27, 60, 51, 22, 16, 16, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
