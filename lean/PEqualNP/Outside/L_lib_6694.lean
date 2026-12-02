import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6694 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((900418705 : Nat) + (2066808284 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((900418705 : Nat) + (2066808284 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((900418705 : Nat) + (2066808284 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((900418705 : Nat) + (2066808284 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([0, 7, 17, 26, 11, 14, 59, 62, 40, 36, 34, 45, 28, 53] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 6, 1, 18, 9, 12, 58, 58, 32, 32, 32, 41, 20, 49, 6, 0, 5, 31, 15, 15, 63, 63, 41, 37, 6, 37, 31, 55, 1, 5, 0, 27, 27, 31, 51, 63, 49, 49, 51, 49, 25, 49, 18, 31, 27, 0, 27, 30, 58, 58, 58, 58, 58, 63, 30, 63, 9, 15, 27, 27, 0, 15, 27, 63, 41, 41, 3, 41, 31, 63, 12, 15, 31, 30, 15, 0, 63, 30, 12, 12, 6, 15, 30, 63, 58, 63, 51, 58, 27, 63, 0, 63, 58, 63, 58, 63, 63, 63, 58, 63, 63, 58, 63, 30, 63, 0, 58, 54, 58, 63, 30, 63, 32, 41, 49, 58, 41, 12, 58, 58, 0, 32, 32, 41, 12, 49, 32, 37, 49, 58, 41, 12, 63, 54, 32, 0, 32, 37, 20, 37, 32, 6, 51, 58, 3, 6, 58, 58, 32, 32, 0, 41, 58, 55, 41, 37, 49, 63, 41, 15, 63, 63, 41, 37, 41, 0, 13, 37, 20, 31, 25, 30, 31, 30, 63, 30, 12, 20, 58, 13, 0, 20, 49, 55, 49, 63, 63, 63, 63, 63, 49, 37, 55, 37, 20, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
