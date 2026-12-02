import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6368 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 20 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1084696380 : Nat) + (1842775659 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1084696380 : Nat) + (1842775659 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1084696380 : Nat) + (1842775659 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1084696380 : Nat) + (1842775659 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 21 (fun j i => Nat.testBit (([47, 61, 4, 13, 8, 30, 32, 37, 41, 35, 2, 38, 52, 42, 50, 56, 59, 16, 49, 21, 55] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 63, 46, 45, 46, 63, 46, 45, 45, 43, 46, 46, 63, 46, 63, 63, 63, 63, 63, 63, 63, 63, 0, 60, 45, 60, 63, 60, 53, 57, 63, 63, 63, 60, 63, 63, 60, 63, 60, 57, 53, 63, 46, 60, 0, 12, 12, 28, 36, 36, 45, 39, 6, 36, 36, 46, 48, 60, 63, 20, 53, 20, 53, 45, 45, 12, 0, 12, 31, 45, 45, 45, 45, 15, 46, 60, 46, 63, 60, 63, 29, 57, 29, 63, 46, 60, 12, 12, 0, 28, 40, 45, 40, 43, 0, 46, 60, 40, 48, 40, 57, 24, 57, 29, 63, 63, 63, 28, 31, 28, 0, 60, 63, 63, 63, 26, 46, 60, 46, 26, 60, 63, 28, 63, 31, 63, 46, 60, 36, 45, 40, 60, 0, 36, 40, 34, 34, 36, 48, 40, 48, 48, 57, 48, 48, 53, 53, 45, 53, 36, 45, 45, 63, 36, 0, 45, 39, 39, 39, 53, 46, 53, 60, 63, 53, 53, 53, 53, 45, 57, 45, 45, 40, 63, 40, 45, 0, 43, 43, 46, 60, 43, 57, 57, 57, 57, 57, 57, 63, 43, 63, 39, 45, 43, 63, 34, 39, 43, 0, 34, 39, 53, 43, 51, 57, 51, 51, 51, 53, 51, 46, 63, 6, 15, 0, 26, 34, 39, 43, 34, 0, 34, 48, 34, 34, 48, 51, 0, 51, 22, 51, 46, 63, 36, 46, 46, 46, 36, 39, 46, 39, 34, 0, 36, 46, 34, 60, 63, 48, 53, 53, 39, 63, 60, 36, 60, 60, 60, 48, 53, 60, 53, 48, 36, 0, 60, 48, 60, 63, 48, 53, 53, 53, 46, 63, 46, 46, 40, 46, 40, 46, 43, 43, 34, 46, 60, 0, 34, 40, 43, 48, 57, 63, 63, 63, 63, 48, 63, 48, 26, 48, 53, 57, 51, 34, 34, 48, 34, 0, 48, 51, 48, 51, 53, 51, 63, 60, 60, 60, 40, 60, 48, 60, 57, 57, 48, 60, 60, 40, 48, 0, 57, 48, 57, 60, 63, 63, 63, 63, 63, 57, 63, 57, 63, 57, 51, 51, 63, 63, 43, 51, 57, 0, 57, 57, 63, 63, 63, 60, 20, 29, 24, 28, 48, 53, 57, 51, 0, 48, 48, 48, 48, 48, 57, 0, 48, 20, 53, 63, 57, 53, 57, 57, 63, 48, 53, 57, 51, 51, 53, 53, 57, 51, 57, 57, 48, 0, 53, 53, 63, 53, 20, 29, 29, 31, 53, 53, 57, 53, 22, 53, 53, 63, 53, 60, 63, 20, 53, 0, 53, 63, 63, 53, 63, 63, 63, 53, 53, 63, 51, 51, 39, 53, 63, 51, 63, 63, 53, 53, 53, 0] : List Nat).getD (j.val * 21 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
