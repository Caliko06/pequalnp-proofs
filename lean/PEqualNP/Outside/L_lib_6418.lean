import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6418 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2963758916 : Nat) + (1803545030 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2963758916 : Nat) + (1803545030 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2963758916 : Nat) + (1803545030 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((2963758916 : Nat) + (1803545030 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([33, 28, 23, 40, 9, 43, 45, 39, 62, 14, 34, 16, 51, 52] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 60, 55, 41, 41, 41, 41, 37, 63, 44, 35, 32, 35, 37, 60, 0, 30, 60, 25, 63, 60, 63, 60, 30, 60, 24, 63, 60, 55, 30, 0, 63, 27, 63, 63, 55, 63, 30, 55, 22, 55, 55, 41, 60, 63, 0, 41, 42, 44, 44, 60, 44, 42, 32, 58, 60, 41, 25, 27, 41, 0, 41, 41, 41, 63, 15, 42, 25, 41, 60, 41, 63, 63, 42, 41, 0, 41, 35, 63, 42, 42, 58, 35, 63, 41, 60, 63, 44, 41, 41, 0, 37, 63, 44, 44, 60, 63, 60, 37, 63, 55, 44, 41, 35, 37, 0, 63, 15, 35, 55, 55, 55, 63, 60, 63, 60, 63, 63, 63, 63, 0, 30, 58, 60, 63, 60, 44, 30, 30, 44, 15, 42, 44, 15, 30, 0, 42, 30, 63, 60, 35, 60, 55, 42, 42, 42, 44, 35, 58, 42, 0, 32, 35, 36, 32, 24, 22, 32, 25, 58, 60, 55, 60, 30, 32, 0, 19, 20, 35, 63, 55, 58, 41, 35, 63, 55, 63, 63, 35, 19, 0, 55, 37, 60, 55, 60, 60, 63, 60, 55, 60, 60, 36, 20, 55, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
