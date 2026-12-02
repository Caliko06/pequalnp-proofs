import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6376 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1961161167 : Nat) + (2216447379 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1961161167 : Nat) + (2216447379 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1961161167 : Nat) + (2216447379 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1961161167 : Nat) + (2216447379 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([63, 39, 43, 46, 51, 52, 21, 58, 33, 40, 3, 22, 28, 15] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 55, 59, 62, 59, 62, 61, 62, 61, 62, 59, 62, 62, 47, 55, 0, 47, 47, 55, 55, 55, 62, 37, 47, 35, 55, 62, 47, 59, 47, 0, 47, 59, 62, 61, 59, 41, 41, 35, 62, 62, 47, 62, 47, 47, 0, 62, 62, 62, 62, 47, 44, 47, 62, 62, 47, 59, 55, 59, 62, 0, 55, 55, 59, 49, 59, 35, 55, 62, 59, 62, 55, 62, 62, 55, 0, 53, 62, 53, 60, 55, 54, 60, 62, 61, 55, 61, 62, 55, 53, 0, 62, 53, 61, 19, 20, 20, 31, 62, 62, 59, 62, 59, 62, 62, 0, 59, 56, 59, 62, 62, 62, 61, 37, 41, 47, 49, 53, 53, 59, 0, 41, 35, 55, 61, 47, 62, 47, 41, 44, 59, 60, 61, 56, 41, 0, 41, 62, 60, 47, 59, 35, 35, 47, 35, 55, 19, 59, 35, 41, 0, 19, 31, 11, 62, 55, 62, 62, 55, 54, 20, 62, 55, 62, 19, 0, 20, 31, 62, 62, 62, 62, 62, 60, 20, 62, 61, 60, 31, 20, 0, 31, 47, 47, 47, 47, 59, 62, 31, 62, 47, 47, 11, 31, 31, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
