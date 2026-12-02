import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7240 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((734674240 : Nat) + (2794850267 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((734674240 : Nat) + (2794850267 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((734674240 : Nat) + (2794850267 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((734674240 : Nat) + (2794850267 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([50, 52, 11, 22, 38, 35, 55, 32, 42, 12, 24, 19, 49, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 54, 59, 54, 54, 51, 54, 48, 34, 62, 56, 51, 51, 62, 54, 0, 62, 54, 54, 54, 54, 48, 62, 60, 60, 54, 53, 60, 59, 62, 0, 31, 47, 43, 59, 43, 43, 15, 26, 3, 59, 59, 54, 54, 31, 0, 54, 54, 54, 54, 62, 30, 30, 18, 54, 62, 54, 54, 47, 54, 0, 34, 54, 34, 46, 46, 62, 54, 54, 62, 51, 54, 43, 54, 34, 0, 51, 34, 43, 47, 59, 51, 51, 59, 54, 54, 59, 54, 54, 51, 0, 54, 62, 62, 62, 51, 53, 53, 48, 48, 43, 54, 34, 34, 54, 0, 34, 44, 56, 51, 48, 60, 34, 62, 43, 62, 46, 43, 62, 34, 0, 46, 56, 59, 59, 62, 62, 60, 15, 30, 46, 47, 62, 44, 46, 0, 28, 31, 60, 60, 56, 60, 26, 30, 62, 59, 62, 56, 56, 28, 0, 26, 56, 60, 51, 54, 3, 18, 54, 51, 51, 51, 59, 31, 26, 0, 51, 59, 51, 53, 59, 54, 54, 51, 53, 48, 59, 60, 56, 51, 0, 53, 62, 60, 59, 62, 62, 59, 53, 60, 62, 60, 60, 59, 53, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
