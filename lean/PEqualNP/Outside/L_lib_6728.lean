import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6728 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4291413818 : Nat) + (208778487 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((4291413818 : Nat) + (208778487 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((4291413818 : Nat) + (208778487 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((4291413818 : Nat) + (208778487 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 15 (fun j i => Nat.testBit (([3, 16, 9, 4, 33, 44, 53, 34, 39, 54, 59, 10, 15, 23, 28] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 18, 11, 7, 35, 46, 55, 35, 35, 55, 51, 11, 11, 7, 21, 18, 0, 17, 20, 49, 60, 49, 50, 55, 50, 57, 18, 21, 21, 20, 11, 17, 0, 13, 41, 41, 61, 43, 43, 63, 57, 11, 13, 21, 13, 7, 20, 13, 0, 0, 12, 21, 6, 7, 20, 63, 12, 13, 21, 20, 35, 49, 41, 0, 0, 41, 49, 35, 35, 55, 57, 43, 43, 55, 61, 46, 60, 41, 12, 41, 0, 61, 46, 46, 62, 63, 46, 46, 63, 60, 55, 49, 61, 21, 49, 61, 0, 55, 55, 55, 63, 63, 63, 55, 61, 35, 50, 43, 6, 35, 46, 55, 0, 35, 50, 51, 2, 46, 55, 62, 35, 55, 43, 7, 35, 46, 55, 35, 0, 55, 63, 46, 7, 55, 63, 55, 50, 63, 20, 55, 62, 55, 50, 55, 0, 63, 62, 63, 55, 62, 51, 57, 57, 63, 57, 63, 63, 51, 63, 63, 0, 43, 63, 63, 63, 11, 18, 11, 12, 43, 46, 63, 2, 46, 62, 43, 0, 11, 18, 12, 11, 21, 13, 13, 43, 46, 63, 46, 7, 63, 63, 11, 0, 7, 13, 7, 21, 21, 21, 55, 63, 55, 55, 55, 55, 63, 18, 7, 0, 21, 21, 20, 13, 20, 61, 60, 61, 62, 63, 62, 63, 12, 13, 21, 0] : List Nat).getD (j.val * 15 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
