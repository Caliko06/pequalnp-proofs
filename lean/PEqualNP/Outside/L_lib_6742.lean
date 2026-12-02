import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6742 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2350110342 : Nat) + (1790811920 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2350110342 : Nat) + (1790811920 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2350110342 : Nat) + (1790811920 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2350110342 : Nat) + (1790811920 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([62, 2, 7, 14, 26, 31, 47, 9, 42, 44, 17, 50, 20, 55, 59, 61] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 58, 63, 46, 58, 63, 63, 63, 58, 60, 63, 58, 60, 63, 63, 63, 58, 0, 6, 6, 18, 30, 46, 11, 34, 46, 19, 34, 22, 54, 58, 63, 63, 6, 0, 6, 30, 23, 39, 13, 46, 46, 23, 54, 23, 39, 63, 63, 46, 6, 6, 0, 30, 30, 46, 13, 46, 46, 30, 58, 30, 63, 63, 63, 58, 18, 30, 30, 0, 30, 63, 25, 58, 60, 25, 58, 30, 63, 58, 63, 63, 30, 23, 30, 30, 0, 63, 29, 63, 63, 29, 63, 30, 63, 63, 63, 63, 46, 39, 46, 63, 63, 0, 45, 46, 46, 63, 63, 63, 63, 63, 63, 63, 11, 13, 13, 25, 29, 45, 0, 11, 45, 25, 58, 29, 63, 25, 45, 58, 34, 46, 46, 58, 63, 46, 11, 0, 46, 58, 58, 60, 63, 58, 63, 60, 46, 46, 46, 60, 63, 46, 45, 46, 0, 60, 60, 60, 63, 63, 60, 63, 19, 23, 30, 25, 29, 63, 25, 58, 60, 0, 49, 21, 49, 49, 49, 58, 34, 54, 58, 58, 63, 63, 58, 58, 60, 49, 0, 54, 54, 58, 63, 60, 22, 23, 30, 30, 30, 63, 29, 60, 60, 21, 54, 0, 54, 63, 60, 63, 54, 39, 63, 63, 63, 63, 63, 63, 63, 49, 54, 54, 0, 63, 63, 63, 58, 63, 63, 58, 63, 63, 25, 58, 63, 49, 58, 63, 63, 0, 63, 63, 63, 63, 63, 63, 63, 63, 45, 63, 60, 49, 63, 60, 63, 63, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
