import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7266 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2208955512 : Nat) + (713659270 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2208955512 : Nat) + (713659270 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2208955512 : Nat) + (713659270 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2208955512 : Nat) + (713659270 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([34, 33, 40, 48, 24, 61, 59, 3, 10, 47, 55, 31, 21, 13, 6] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 35, 42, 50, 58, 63, 58, 35, 42, 46, 54, 63, 54, 46, 38, 35, 0, 32, 49, 56, 53, 49, 35, 43, 45, 53, 63, 53, 45, 38, 42, 32, 0, 56, 56, 60, 58, 43, 42, 46, 63, 63, 60, 45, 46, 50, 49, 56, 0, 56, 60, 58, 50, 58, 63, 54, 63, 53, 60, 54, 58, 56, 56, 56, 0, 60, 58, 27, 26, 63, 63, 30, 29, 29, 30, 63, 53, 60, 60, 60, 0, 63, 63, 63, 63, 63, 63, 53, 45, 63, 58, 49, 58, 58, 58, 63, 0, 43, 58, 63, 63, 63, 63, 63, 63, 35, 35, 43, 50, 27, 63, 43, 0, 2, 43, 35, 27, 17, 9, 7, 42, 43, 42, 58, 26, 63, 58, 2, 0, 46, 63, 30, 30, 9, 2, 46, 45, 46, 63, 63, 63, 63, 43, 46, 0, 63, 63, 63, 45, 46, 54, 53, 63, 54, 63, 63, 63, 35, 63, 63, 0, 63, 53, 63, 54, 63, 63, 63, 63, 30, 63, 63, 27, 30, 63, 63, 0, 29, 29, 30, 54, 53, 60, 53, 29, 53, 63, 17, 30, 63, 53, 29, 0, 29, 22, 46, 45, 45, 60, 29, 45, 63, 9, 9, 45, 63, 29, 29, 0, 7, 38, 38, 46, 54, 30, 63, 63, 7, 2, 46, 54, 30, 22, 7, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
