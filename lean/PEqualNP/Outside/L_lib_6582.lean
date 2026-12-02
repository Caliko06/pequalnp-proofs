import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6582 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((208240618 : Nat) + (2549957181 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((208240618 : Nat) + (2549957181 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((208240618 : Nat) + (2549957181 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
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
      have hT : Nat.testBit ((208240618 : Nat) + (2549957181 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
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
  have hn := key 14 (fun j i => Nat.testBit (([16, 46, 63, 6, 41, 60, 58, 32, 54, 35, 37, 1, 27, 8] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 62, 62, 20, 49, 28, 24, 0, 20, 49, 49, 17, 25, 24, 62, 0, 62, 38, 47, 62, 62, 44, 62, 47, 47, 47, 62, 44, 62, 62, 0, 62, 61, 62, 62, 62, 62, 59, 61, 61, 59, 62, 20, 38, 62, 0, 47, 62, 62, 38, 38, 39, 39, 4, 31, 4, 49, 47, 61, 47, 0, 61, 59, 40, 62, 43, 45, 33, 59, 40, 28, 62, 62, 62, 61, 0, 62, 44, 62, 62, 61, 61, 62, 44, 24, 62, 62, 62, 59, 62, 0, 42, 62, 59, 62, 59, 59, 42, 0, 44, 62, 38, 40, 44, 42, 0, 38, 33, 33, 33, 59, 40, 20, 62, 62, 38, 62, 62, 62, 38, 0, 39, 39, 49, 62, 62, 49, 47, 59, 39, 43, 62, 59, 33, 39, 0, 39, 33, 59, 43, 49, 47, 61, 39, 45, 61, 62, 33, 39, 39, 0, 33, 61, 45, 17, 47, 61, 4, 33, 61, 59, 33, 49, 33, 33, 0, 25, 0, 25, 62, 59, 31, 59, 62, 59, 59, 62, 59, 61, 25, 0, 25, 24, 44, 62, 4, 40, 44, 42, 40, 62, 43, 45, 0, 25, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
