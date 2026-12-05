import PEqualNP.Defs

private theorem l24584_shift_ne (a b t : Fin 3) (h : a ≠ b) :
    a + t ≠ b + t := by
  exact (by decide +kernel : ∀ x y z : Fin 3, x ≠ y → x + z ≠ y + z) a b t h

private theorem l24584_sub_ne (a b t : Fin 3) (h : a ≠ b) :
    a - t ≠ b - t := by
  exact (by decide +kernel : ∀ x y z : Fin 3, x ≠ y → x - z ≠ y - z) a b t h

private theorem l24584_sub_self : ∀ a : Fin 3, a - a = 0 := by
  decide +kernel

private theorem l24584_zero_add : ∀ a : Fin 3, 0 + a = a := by
  decide +kernel

private theorem l24584_sub_add : ∀ a b : Fin 3, (a - b) + b = a := by
  decide +kernel

private theorem l24584_add_sub : ∀ a b : Fin 3, (a + b) - b = a := by
  decide +kernel

private theorem l24584_sub_nonzero : ∀ a b : Fin 3, b ≠ a → a - b ≠ 0 := by
  decide +kernel

private theorem l24584_add_ne : ∀ a d : Fin 3, d ≠ 0 → a ≠ d + a := by
  decide +kernel

private theorem l24584_card_nonzero :
    Fintype.card {d : Fin 3 // d ≠ 0} = 2 := by
  decide +kernel

theorem PEqualNP.Outside.L_lib_24584 :
    ∀ (n k : ℕ) (adjA : Fin n → Fin n → Bool) (adjB : Fin k → Fin k → Bool) (u : Fin n) (v : Fin k),
  (∀ x y, adjA x y = adjA y x) → (∀ x, adjA x x = false) →
  (∀ x y, adjB x y = adjB y x) → (∀ x, adjB x x = false) →
  3 * (Finset.univ.filter fun p : (Fin n → Fin 3) × (Fin k → Fin 3) =>
      (∀ x y, adjA x y = true → p.1 x ≠ p.1 y) ∧ (∀ x y, adjB x y = true → p.2 x ≠ p.2 y) ∧
      p.1 u ≠ p.2 v).card =
  2 * ((Finset.univ.filter fun c : Fin n → Fin 3 => ∀ x y, adjA x y = true → c x ≠ c y).card *
       (Finset.univ.filter fun c : Fin k → Fin 3 => ∀ x y, adjB x y = true → c x ≠ c y).card) := by
  classical
  intro n k adjA adjB u v _ _ _ _
  let properA (c : Fin n → Fin 3) := ∀ x y, adjA x y = true → c x ≠ c y
  let properB (c : Fin k → Fin 3) := ∀ x y, adjB x y = true → c x ≠ c y
  let A := {c // properA c}
  let B := {c // properB c}
  let Z := {c // properB c ∧ c v = 0}
  let D := {d : Fin 3 // d ≠ 0}
  let separated (p : (Fin n → Fin 3) × (Fin k → Fin 3)) :=
    properA p.1 ∧ properB p.2 ∧ p.1 u ≠ p.2 v
  let S := {p // separated p}

  let normalize (b : B) : Z :=
    ⟨fun x => b.val x - b.val v,
      ⟨fun x y h => l24584_sub_ne _ _ _ (b.property x y h), l24584_sub_self _⟩⟩
  let shift (z : Z) (t : Fin 3) : B :=
    ⟨fun x => z.val x + t, fun x y h => l24584_shift_ne _ _ _ (z.property.1 x y h)⟩
  have shift_at (z : Z) (t : Fin 3) : (shift z t).val v = t := by
    change z.val v + t = t
    rw [z.property.2, l24584_zero_add]
  have shift_normalize (b : B) : shift (normalize b) (b.val v) = b := by
    apply Subtype.ext
    funext x
    exact l24584_sub_add _ _
  have normalize_shift (z : Z) (t : Fin 3) : normalize (shift z t) = z := by
    apply Subtype.ext
    funext x
    change (z.val x + t) - (shift z t).val v = z.val x
    rw [shift_at, l24584_add_sub]

  let allB : B ≃ Z × Fin 3 :=
    { toFun := fun b => (normalize b, b.val v)
      invFun := fun q => shift q.1 q.2
      left_inv := shift_normalize
      right_inv := fun q => Prod.ext (normalize_shift q.1 q.2) (shift_at q.1 q.2) }

  let sep : S ≃ A × (Z × D) :=
    { toFun := fun p =>
        (⟨p.val.1, p.property.1⟩,
          normalize ⟨p.val.2, p.property.2.1⟩,
          ⟨p.val.2 v - p.val.1 u, l24584_sub_nonzero _ _ p.property.2.2⟩)
      invFun := fun q =>
        let b := shift q.2.1 (q.2.2.val + q.1.val u)
        ⟨(q.1.val, b.val), ⟨q.1.property, b.property, by
          change q.1.val u ≠ (shift q.2.1 (q.2.2.val + q.1.val u)).val v
          rw [shift_at]
          exact l24584_add_ne _ _ q.2.2.property⟩⟩
      left_inv := by
        intro p
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · let b : B := ⟨p.val.2, p.property.2.1⟩
          change (shift (normalize b) ((b.val v - p.val.1 u) + p.val.1 u)).val = b.val
          rw [l24584_sub_add, shift_normalize]
      right_inv := by
        rintro ⟨a, z, d⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact normalize_shift z (d.val + a.val u)
          · apply Subtype.ext
            change (shift z (d.val + a.val u)).val v - a.val u = d.val
            rw [shift_at, l24584_add_sub] }

  have hb : Fintype.card B = Fintype.card Z * 3 := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr allB
  have hd : Fintype.card D = 2 := l24584_card_nonzero
  have hs : Fintype.card S = Fintype.card A * (Fintype.card Z * 2) := by
    simpa only [Fintype.card_prod, hd] using Fintype.card_congr sep
  have hcount : 3 * Fintype.card S = 2 * (Fintype.card A * Fintype.card B) := by
    rw [hs, hb]
    ac_rfl
  change 3 * (Finset.univ.filter separated).card =
    2 * ((Finset.univ.filter properA).card * (Finset.univ.filter properB).card)
  simpa only [S, A, B, Fintype.card_subtype] using hcount