import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7092 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1921371671 : Nat) + (2669640174 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1921371671 : Nat) + (2669640174 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1921371671 : Nat) + (2669640174 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1921371671 : Nat) + (2669640174 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([23, 4, 63, 29, 9, 30, 15, 43, 45, 46, 33, 40, 52, 57, 16, 34] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 22, 55, 31, 31, 31, 31, 55, 61, 62, 55, 62, 55, 61, 22, 55, 22, 0, 62, 21, 13, 22, 13, 47, 36, 36, 36, 36, 36, 61, 20, 36, 55, 62, 0, 61, 61, 62, 47, 47, 61, 62, 61, 62, 62, 61, 62, 62, 31, 21, 61, 0, 13, 31, 31, 61, 61, 62, 61, 61, 61, 61, 24, 62, 31, 13, 61, 13, 0, 31, 13, 41, 41, 47, 41, 41, 61, 41, 24, 42, 31, 22, 62, 31, 31, 0, 31, 62, 62, 62, 62, 62, 62, 62, 26, 62, 31, 13, 47, 31, 13, 31, 0, 47, 47, 47, 47, 47, 62, 61, 31, 47, 55, 47, 47, 61, 41, 62, 47, 0, 47, 47, 41, 42, 62, 41, 42, 42, 61, 36, 61, 61, 41, 62, 47, 47, 0, 47, 41, 41, 61, 61, 61, 47, 62, 36, 62, 62, 47, 62, 47, 47, 47, 0, 47, 42, 62, 62, 62, 42, 55, 36, 61, 61, 41, 62, 47, 41, 41, 47, 0, 41, 53, 41, 32, 32, 62, 36, 62, 61, 41, 62, 47, 42, 41, 42, 41, 0, 36, 41, 32, 42, 55, 36, 62, 61, 61, 62, 62, 62, 61, 62, 53, 36, 0, 61, 20, 54, 61, 61, 61, 61, 41, 62, 61, 41, 61, 62, 41, 41, 61, 0, 24, 42, 22, 20, 62, 24, 24, 26, 31, 42, 61, 62, 32, 32, 20, 24, 0, 32, 55, 36, 62, 62, 42, 62, 47, 42, 47, 42, 32, 42, 54, 42, 32, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
