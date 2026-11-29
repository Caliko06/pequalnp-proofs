import Mathlib

namespace PEqualNP.Outside.L_lib_409

private def witness (n : ℕ) (row : Fin (n + 3)) (ctx : Fin (n + 2)) (b : Bool) : Fin (n + 2) :=
  if b then
    if row.val = n + 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  else
    if h : row.val < n + 2 then ⟨row.val, h⟩ else ctx

end PEqualNP.Outside.L_lib_409

theorem PEqualNP.Outside.L_lib_409 : (∀ n : ℕ,
  ∃ Y : Fin (n + 3) → Fin (n + 2) → Bool → Fin (n + 2),
    let edge := fun row => ∃ z, (Y row z true).val = 0
    let decoded := fun (lookup : Fin (n + 2) → Bool) r =>
      ∃ ctx, lookup (Y r ctx false) = true
    (¬ ∃ table : Fin (n + 2) → Bool, ∀ r, decoded table r ↔ edge r) ∧
    (∀ omitted : Fin (n + 3), ∃ lookup : Fin (n + 2) → Bool,
      ∀ row, row ≠ omitted → (decoded lookup row ↔ edge row))) := by
  intro n
  refine ⟨PEqualNP.Outside.L_lib_409.witness n, ?_⟩
  dsimp only
  have h_edge : ∀ row : Fin (n + 3),
      (∃ z : Fin (n + 2), (PEqualNP.Outside.L_lib_409.witness n row z true).val = 0) ↔
        row.val = n + 2 := by
    intro row
    simp only [PEqualNP.Outside.L_lib_409.witness, ↓reduceIte]
    split_ifs with h
    · simp [h]
    · simp [h]
  constructor
  · rintro ⟨table, htable⟩
    have hfalse : ∀ i : Fin (n + 2), table i = false := by
      intro i
      have hi_lt : i.val < n + 3 := by omega
      let r : Fin (n + 3) := ⟨i.val, hi_lt⟩
      have hne : r.val ≠ n + 2 := by dsimp [r]; omega
      have hnot : ¬ (∃ z : Fin (n + 2),
          (PEqualNP.Outside.L_lib_409.witness n r z true).val = 0) := by
        rw [h_edge]
        exact hne
      have hdec : ¬ (∃ ctx : Fin (n + 2),
          table (PEqualNP.Outside.L_lib_409.witness n r ctx false) = true) := by
        intro hd
        exact hnot ((htable r).mp hd)
      have hval : PEqualNP.Outside.L_lib_409.witness n r ⟨0, by omega⟩ false = i := by
        simp only [PEqualNP.Outside.L_lib_409.witness, Bool.false_eq_true, ↓reduceIte]
        have hlt : r.val < n + 2 := by dsimp [r]; omega
        simp only [hlt, ↓reduceDIte]
        ext
        rfl
      cases hti : table i
      · rfl
      · exfalso
        apply hdec
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hval, hti]
    have hlast_edge : ∃ z : Fin (n + 2),
        (PEqualNP.Outside.L_lib_409.witness n ⟨n + 2, by omega⟩ z true).val = 0 := by
      rw [h_edge]
    rcases (htable ⟨n + 2, by omega⟩).mpr hlast_edge with ⟨ctx, hctx⟩
    have hctx_val : PEqualNP.Outside.L_lib_409.witness n ⟨n + 2, by omega⟩ ctx false = ctx := by
      simp [PEqualNP.Outside.L_lib_409.witness]
    rw [hctx_val, hfalse ctx] at hctx
    exact Bool.false_ne_true hctx
  · intro omitted
    by_cases hom : omitted.val = n + 2
    · refine ⟨fun _ => false, ?_⟩
      intro row hne
      have hrow_ne : row.val ≠ n + 2 := by
        intro heq
        apply hne
        ext
        omega
      constructor
      · rintro ⟨ctx, hctx⟩
        exact absurd hctx Bool.false_ne_true
      · intro he
        rw [h_edge] at he
        exact absurd he hrow_ne
    · refine ⟨fun i => decide (i.val = omitted.val), ?_⟩
      intro row hne
      rw [h_edge]
      constructor
      · rintro ⟨ctx, hctx⟩
        by_cases hlt : row.val < n + 2
        · have hw : PEqualNP.Outside.L_lib_409.witness n row ctx false = ⟨row.val, hlt⟩ := by
            simp [PEqualNP.Outside.L_lib_409.witness, hlt]
          rw [hw] at hctx
          simp only [decide_eq_true_eq] at hctx
          exfalso
          apply hne
          ext
          exact hctx
        · omega
      · intro hrow_eq
        refine ⟨⟨omitted.val, by omega⟩, ?_⟩
        have hnlt : ¬ (row.val < n + 2) := by omega
        have hw : PEqualNP.Outside.L_lib_409.witness n row ⟨omitted.val, by omega⟩ false =
            ⟨omitted.val, by omega⟩ := by
          simp [PEqualNP.Outside.L_lib_409.witness, hnlt]
        rw [hw]
        simp
