import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7022 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1646851417 : Nat) + (2625058392 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1646851417 : Nat) + (2625058392 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1646851417 : Nat) + (2625058392 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1646851417 : Nat) + (2625058392 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([19, 35, 25, 21, 30, 41, 63, 15, 0, 10, 58, 6, 44, 49, 54] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 51, 27, 23, 31, 57, 55, 31, 18, 27, 51, 23, 62, 51, 55, 51, 0, 57, 55, 62, 43, 55, 47, 34, 43, 51, 39, 47, 51, 55, 27, 57, 0, 17, 31, 57, 61, 31, 24, 27, 57, 31, 61, 57, 62, 23, 55, 17, 0, 31, 61, 61, 31, 20, 31, 62, 23, 61, 17, 55, 31, 62, 31, 31, 0, 62, 62, 31, 28, 26, 62, 22, 62, 62, 62, 57, 43, 57, 61, 62, 0, 61, 47, 40, 43, 57, 47, 40, 57, 62, 55, 55, 61, 61, 62, 61, 0, 47, 62, 62, 62, 62, 62, 61, 62, 31, 47, 31, 31, 31, 47, 47, 0, 11, 11, 62, 7, 47, 61, 62, 18, 34, 24, 20, 28, 40, 62, 11, 0, 2, 56, 2, 40, 33, 34, 27, 43, 27, 31, 26, 43, 62, 11, 2, 0, 26, 2, 46, 57, 62, 51, 51, 57, 62, 62, 57, 62, 62, 56, 26, 0, 62, 62, 57, 62, 23, 39, 31, 23, 22, 47, 62, 7, 2, 2, 62, 0, 46, 55, 22, 62, 47, 61, 61, 62, 40, 62, 47, 40, 46, 62, 46, 0, 61, 62, 51, 51, 57, 17, 62, 57, 61, 61, 33, 57, 57, 55, 61, 0, 55, 55, 55, 62, 55, 62, 62, 62, 62, 34, 62, 62, 22, 62, 55, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
