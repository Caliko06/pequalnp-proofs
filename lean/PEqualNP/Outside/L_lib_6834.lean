import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6834 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3394163567 : Nat) + (976089298 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((3394163567 : Nat) + (976089298 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((3394163567 : Nat) + (976089298 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((3394163567 : Nat) + (976089298 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([5, 33, 48, 53, 60, 36, 39, 12, 15, 0, 6, 17, 51, 57] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 37, 52, 37, 52, 37, 37, 13, 13, 4, 7, 21, 55, 49, 37, 0, 49, 49, 56, 37, 37, 41, 43, 32, 37, 49, 49, 49, 52, 49, 0, 52, 56, 52, 55, 56, 63, 32, 54, 49, 49, 56, 37, 49, 52, 0, 52, 52, 55, 52, 63, 52, 55, 49, 55, 49, 52, 56, 56, 52, 0, 52, 63, 28, 63, 56, 62, 56, 63, 56, 37, 37, 52, 52, 52, 0, 37, 4, 37, 32, 4, 52, 55, 56, 37, 37, 55, 55, 63, 37, 0, 37, 7, 37, 7, 55, 55, 63, 13, 41, 56, 52, 28, 4, 37, 0, 13, 4, 4, 29, 63, 56, 13, 43, 63, 63, 63, 37, 7, 13, 0, 13, 7, 29, 63, 63, 4, 32, 32, 52, 56, 32, 37, 4, 13, 0, 4, 16, 49, 56, 7, 37, 54, 55, 62, 4, 7, 4, 7, 4, 0, 23, 55, 63, 21, 49, 49, 49, 56, 52, 55, 29, 29, 16, 23, 0, 49, 49, 55, 49, 49, 55, 63, 55, 55, 63, 63, 49, 55, 49, 0, 49, 49, 49, 56, 49, 56, 56, 63, 56, 63, 56, 63, 49, 49, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
