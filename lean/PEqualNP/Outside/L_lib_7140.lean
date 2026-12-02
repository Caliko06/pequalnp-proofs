import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7140 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1536087827 : Nat) + (200126849 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1536087827 : Nat) + (200126849 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1536087827 : Nat) + (200126849 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1536087827 : Nat) + (200126849 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([53, 39, 15, 45, 10, 4, 30, 54, 18, 23, 32, 1, 24, 59] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 37, 63, 61, 63, 52, 63, 52, 52, 21, 52, 49, 61, 63, 37, 0, 7, 37, 46, 38, 63, 38, 38, 7, 38, 37, 63, 63, 63, 7, 0, 13, 11, 13, 31, 63, 31, 31, 46, 13, 31, 63, 61, 37, 13, 0, 46, 37, 63, 63, 63, 63, 41, 41, 61, 63, 63, 46, 11, 46, 0, 6, 26, 62, 26, 31, 42, 11, 26, 58, 52, 38, 13, 37, 6, 0, 22, 52, 22, 22, 36, 5, 20, 63, 63, 63, 31, 63, 26, 22, 0, 62, 26, 31, 62, 31, 26, 63, 52, 38, 63, 63, 62, 52, 62, 0, 22, 22, 52, 52, 62, 63, 52, 38, 31, 63, 26, 22, 26, 22, 0, 22, 34, 16, 26, 58, 21, 7, 31, 63, 31, 22, 31, 22, 22, 0, 52, 21, 31, 63, 52, 38, 46, 41, 42, 36, 62, 52, 34, 52, 0, 33, 16, 58, 49, 37, 13, 41, 11, 5, 31, 52, 16, 21, 33, 0, 16, 49, 61, 63, 31, 61, 26, 20, 26, 62, 26, 31, 16, 16, 0, 58, 63, 63, 63, 63, 58, 63, 63, 63, 58, 63, 58, 49, 58, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
