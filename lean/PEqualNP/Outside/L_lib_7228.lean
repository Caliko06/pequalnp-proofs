import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7228 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1856666413 : Nat) + (1776412570 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((1856666413 : Nat) + (1776412570 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((1856666413 : Nat) + (1776412570 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((1856666413 : Nat) + (1776412570 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 16 (fun j i => Nat.testBit (([36, 48, 59, 26, 0, 33, 3, 39, 54, 40, 46, 12, 5, 45, 53, 17] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 52, 63, 60, 32, 37, 38, 38, 52, 44, 44, 44, 37, 44, 52, 52, 52, 0, 58, 58, 32, 49, 51, 52, 52, 32, 60, 60, 52, 60, 52, 49, 63, 58, 0, 58, 58, 57, 51, 63, 63, 58, 63, 63, 63, 63, 63, 57, 60, 58, 58, 0, 24, 58, 18, 63, 58, 58, 58, 28, 31, 63, 63, 24, 32, 32, 58, 24, 0, 32, 1, 38, 52, 32, 44, 4, 4, 44, 52, 16, 37, 49, 57, 58, 32, 0, 1, 37, 52, 32, 44, 44, 37, 37, 49, 49, 38, 51, 51, 18, 1, 1, 0, 7, 51, 43, 43, 15, 7, 43, 51, 1, 38, 52, 63, 63, 38, 37, 7, 0, 38, 44, 38, 44, 37, 37, 37, 51, 52, 52, 63, 58, 52, 52, 51, 38, 0, 60, 38, 60, 52, 63, 52, 52, 44, 32, 58, 58, 32, 32, 43, 44, 60, 0, 44, 44, 44, 44, 60, 57, 44, 60, 63, 58, 44, 44, 43, 38, 38, 44, 0, 44, 44, 44, 63, 63, 44, 60, 63, 28, 4, 44, 15, 44, 60, 44, 44, 0, 4, 44, 60, 28, 37, 52, 63, 31, 4, 37, 7, 37, 52, 44, 44, 4, 0, 37, 37, 1, 44, 60, 63, 63, 44, 37, 43, 37, 63, 44, 44, 44, 37, 0, 37, 57, 52, 52, 63, 63, 52, 49, 51, 37, 52, 60, 63, 60, 37, 37, 0, 49, 52, 49, 57, 24, 16, 49, 1, 51, 52, 57, 63, 28, 1, 57, 49, 0] : List Nat).getD (j.val * 16 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
