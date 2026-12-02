import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6976 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((515297878 : Nat) + (4050643211 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((515297878 : Nat) + (4050643211 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((515297878 : Nat) + (4050643211 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((515297878 : Nat) + (4050643211 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([23, 27, 18, 54, 9, 43, 15, 6, 20, 45, 53, 60, 40, 33] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 31, 22, 55, 31, 59, 31, 22, 22, 55, 55, 55, 59, 55, 31, 0, 19, 59, 11, 59, 31, 31, 31, 59, 59, 59, 59, 59, 22, 19, 0, 22, 24, 59, 31, 22, 22, 59, 55, 58, 58, 34, 55, 59, 22, 0, 59, 59, 55, 38, 52, 55, 55, 52, 58, 55, 31, 11, 24, 59, 0, 41, 13, 13, 29, 41, 57, 57, 41, 41, 59, 59, 59, 59, 41, 0, 11, 42, 59, 41, 59, 59, 42, 41, 31, 31, 31, 55, 13, 11, 0, 7, 31, 13, 55, 44, 44, 41, 22, 31, 22, 38, 13, 42, 7, 0, 22, 44, 55, 52, 44, 39, 22, 31, 22, 52, 29, 59, 31, 22, 0, 52, 52, 52, 52, 52, 55, 59, 59, 55, 41, 41, 13, 44, 52, 0, 37, 44, 44, 41, 55, 59, 55, 55, 57, 59, 55, 55, 52, 37, 0, 52, 57, 37, 55, 59, 58, 52, 57, 59, 44, 52, 52, 44, 52, 0, 44, 57, 59, 59, 58, 58, 41, 42, 44, 44, 52, 44, 57, 44, 0, 41, 55, 59, 34, 55, 41, 41, 41, 39, 52, 41, 37, 57, 41, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
