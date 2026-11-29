import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_2662

lemma sign_sq {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [CommRing K]
    (π : Equiv.Perm α) : ((Equiv.Perm.sign π : ℤ) : K) ^ 2 = 1 := by
  have h := Int.units_eq_one_or (Equiv.Perm.sign π)
  rcases h with h | h <;> simp [h]

end PEqualNP.Outside.L_lib_2662

theorem PEqualNP.Outside.L_lib_2662 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] (n : Nat) (G : Finset (Fin n × Fin n)),
  let E := ↥G
  let V := Sum (Fin n) E
  let C : Matrix V V K := Sum.elim
    (fun u => Sum.elim (fun _ => 0) (fun e : E => if u = e.val.1 then 1 else 0))
    (fun e : E => Sum.elim (fun v => if e.val.2 = v then 1 else 0) (fun _ => 0))
  ∀ (T : Finset (Fin n)) (H : Finset E),
    let S : Finset V := T.disjSum H
    (Matrix.det (C.submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)))^2 =
      if ∃ σ : Equiv.Perm ↥T, ∀ e : Fin n × Fin n,
        (∃ z ∈ H, (z : Fin n × Fin n) = e) ↔ ∃ u : ↥T, e = (u.val, (σ u).val)
      then 1 else 0) := by
  dsimp only
  intro K _ n G T H
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let E := ↥G
  let V := Sum (Fin n) E
  let C : Matrix V V K := Sum.elim
    (fun u => Sum.elim (fun _ => 0) (fun e : E => if u = e.val.1 then 1 else 0))
    (fun e : E => Sum.elim (fun v => if e.val.2 = v then 1 else 0) (fun _ => 0))
  let S : Finset V := T.disjSum H
  let M : Matrix ↥S ↥S K := C.submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)
  have hC_entry : ∀ a b : V, C a b = 0 ∨ C a b = 1 := by
    intro a b
    cases a with
    | inl u =>
      cases b with
      | inl v => left; rfl
      | inr e =>
        dsimp only [C, Sum.elim_inl, Sum.elim_inr]
        by_cases h : u = e.val.1
        · right; simp [h]
        · left; simp [h]
    | inr e =>
      cases b with
      | inl v =>
        dsimp only [C, Sum.elim_inl, Sum.elim_inr]
        by_cases h : e.val.2 = v
        · right; simp [h]
        · left; simp [h]
      | inr e' => left; rfl
  have hC_one_iff : ∀ a b : V, C a b = 1 ↔
      (∃ (u : Fin n) (e : E), a = Sum.inl u ∧ b = Sum.inr e ∧ u = e.val.1) ∨
      (∃ (e : E) (v : Fin n), a = Sum.inr e ∧ b = Sum.inl v ∧ e.val.2 = v) := by
    intro a b
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        dsimp only [C, Sum.elim_inl]
        simp
      | inr e =>
        dsimp only [C, Sum.elim_inl, Sum.elim_inr]
        by_cases h : u = e.val.1
        · simp [h]
          exact ⟨e, rfl, rfl⟩
        · simp [h]
          intro x hx1 hx2
          cases hx2
          exact h (Sum.inl.inj hx1)
    | inr e =>
      cases b with
      | inl v =>
        dsimp only [C, Sum.elim_inl, Sum.elim_inr]
        by_cases h : e.val.2 = v
        · simp [h]
          exact ⟨e, rfl, congrArg Sum.inl h.symm⟩
        · simp [h]
          intro x hx1 hx2
          cases hx1
          exact h (Sum.inl.inj hx2).symm
      | inr e' =>
        dsimp only [C, Sum.elim_inr]
        simp
  have hprod_val : ∀ π : Equiv.Perm ↥S,
      (∏ i : ↥S, M (π i) i) = if ∀ i : ↥S, M (π i) i = 1 then (1 : K) else 0 := by
    intro π
    by_cases hall : ∀ i : ↥S, M (π i) i = 1
    · rw [if_pos hall]
      exact Finset.prod_eq_one fun i _ => hall i
    · rw [if_neg hall]
      push_neg at hall
      rcases hall with ⟨i₀, hi₀⟩
      have h0 : M (π i₀) i₀ = 0 := by
        rcases hC_entry (π i₀).val i₀.val with h | h
        · exact h
        · exact absurd h hi₀
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) h0
  have huniq : ∀ π₁ π₂ : Equiv.Perm ↥S,
      (∀ i : ↥S, M (π₁ i) i = 1) → (∀ i : ↥S, M (π₂ i) i = 1) → π₁ = π₂ := by
    intro π₁ π₂ h1 h2
    ext x
    rcases Finset.mem_disjSum.mp x.2 with ⟨u, _, hxu⟩ | ⟨e, _, hxe⟩
    · have hx1 := (hC_one_iff (π₁ x).val x.val).mp (h1 x)
      have hx2 := (hC_one_iff (π₂ x).val x.val).mp (h2 x)
      rw [← hxu] at hx1 hx2
      rcases hx1 with ⟨_, _, _, hbot, _⟩ | ⟨e₁, v₁, hpe1, hv1, hEq1⟩
      · cases hbot
      · rcases hx2 with ⟨_, _, _, hbot, _⟩ | ⟨e₂, v₂, hpe2, hv2, hEq2⟩
        · cases hbot
        · cases hv1; cases hv2
          have he₂H : e₂ ∈ H := by
            have := (π₂ x).2
            rw [hpe2] at this
            exact Finset.inr_mem_disjSum.mp this
          let y₂ : ↥S := ⟨Sum.inr e₂, Finset.inr_mem_disjSum.mpr he₂H⟩
          have hsnd_inj : e₁ = e₂ := by
            have hz := (hC_one_iff (π₁ (π₁.symm y₂)).val (π₁.symm y₂).val).mp (h1 (π₁.symm y₂))
            simp only [Equiv.apply_symm_apply] at hz
            rcases hz with ⟨_, _, hbot, _, _⟩ | ⟨e₂', v₂', he2', hv2', hEq2'⟩
            · cases hbot
            · cases he2'
              have hzx : π₁.symm y₂ = x := Subtype.ext (by rw [hv2', ← hEq2', hEq2, hxu])
              have hy : y₂ = π₁ x := by rw [← hzx, Equiv.apply_symm_apply]
              have hval : (Sum.inr e₂ : V) = Sum.inr e₁ := by
                have := congrArg Subtype.val hy
                rw [hpe1] at this
                exact this
              exact (Sum.inr.inj hval).symm
          rw [hpe1, hpe2, hsnd_inj]
    · have hx1 := (hC_one_iff (π₁ x).val x.val).mp (h1 x)
      have hx2 := (hC_one_iff (π₂ x).val x.val).mp (h2 x)
      rw [← hxe] at hx1 hx2
      rcases hx1 with ⟨u₁, e₁, hpu1, he1, hEq1⟩ | ⟨_, _, _, hbot, _⟩
      · rcases hx2 with ⟨u₂, e₂, hpu2, he2, hEq2⟩ | ⟨_, _, _, hbot, _⟩
        · cases he1; cases he2
          rw [hpu1, hpu2, hEq1, hEq2]
        · cases hbot
      · cases hbot
  have hiff : (∃ π : Equiv.Perm ↥S, ∀ i : ↥S, M (π i) i = 1) ↔
      (∃ σ : Equiv.Perm ↥T, ∀ e : Fin n × Fin n,
        (∃ z ∈ H, (z : Fin n × Fin n) = e) ↔ ∃ u : ↥T, e = (u.val, (σ u).val)) := by
    constructor
    · rintro ⟨π, hπ⟩
      have hmap_inl : ∀ u : ↥T, ∃ e : E, e ∈ H ∧
          (π ⟨Sum.inl u.val, Finset.inl_mem_disjSum.mpr u.2⟩).val = Sum.inr e ∧ e.val.2 = u.val := by
        intro u
        let x : ↥S := ⟨Sum.inl u.val, Finset.inl_mem_disjSum.mpr u.2⟩
        have hx := (hC_one_iff (π x).val x.val).mp (hπ x)
        rcases hx with ⟨_, _, _, hbot, _⟩ | ⟨e, v, hpe, hv, hEq⟩
        · cases hbot
        · cases hv
          have heH : e ∈ H := by
            have := (π x).2
            rw [hpe] at this
            exact Finset.inr_mem_disjSum.mp this
          exact ⟨e, heH, hpe, hEq⟩
      have hmap_inr : ∀ (e : E) (heH : e ∈ H), ∃ u : ↥T,
          (π ⟨Sum.inr e, Finset.inr_mem_disjSum.mpr heH⟩).val = Sum.inl u.val ∧ u.val = e.val.1 := by
        intro e heH
        let x : ↥S := ⟨Sum.inr e, Finset.inr_mem_disjSum.mpr heH⟩
        have hx := (hC_one_iff (π x).val x.val).mp (hπ x)
        rcases hx with ⟨u, e', hpu, he', hEq⟩ | ⟨_, _, _, hbot, _⟩
        · cases he'
          have huT : u ∈ T := by
            have := (π x).2
            rw [hpu] at this
            exact Finset.inl_mem_disjSum.mp this
          exact ⟨⟨u, huT⟩, hpu, hEq⟩
        · cases hbot
      have hsq : ∀ u : ↥T, ∃ w : ↥T,
          (π (π ⟨Sum.inl u.val, Finset.inl_mem_disjSum.mpr u.2⟩)).val = Sum.inl w.val := by
        intro u
        rcases hmap_inl u with ⟨e, heH, hpe, _⟩
        rcases hmap_inr e heH with ⟨w, hpw, _⟩
        refine ⟨w, ?_⟩
        have h1 : π ⟨Sum.inl u.val, Finset.inl_mem_disjSum.mpr u.2⟩ =
            ⟨Sum.inr e, Finset.inr_mem_disjSum.mpr heH⟩ := Subtype.ext hpe
        rw [h1]
        exact hpw
      let g : ↥T → ↥T := fun u => Classical.choose (hsq u)
      have hg_spec : ∀ u : ↥T,
          (π (π ⟨Sum.inl u.val, Finset.inl_mem_disjSum.mpr u.2⟩)).val = Sum.inl (g u).val :=
        fun u => Classical.choose_spec (hsq u)
      have hg_inj : Function.Injective g := by
        intro u₁ u₂ hgu
        have h1 : π (π ⟨Sum.inl u₁.val, Finset.inl_mem_disjSum.mpr u₁.2⟩) =
            π (π ⟨Sum.inl u₂.val, Finset.inl_mem_disjSum.mpr u₂.2⟩) :=
          Subtype.ext (by rw [hg_spec u₁, hg_spec u₂, hgu])
        have h2 := π.injective (π.injective h1)
        exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h2))
      let σ_inv : Equiv.Perm ↥T := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨σ_inv.symm, fun e => ?_⟩
      constructor
      · rintro ⟨z, hzH, rfl⟩
        rcases hmap_inr z hzH with ⟨u, hpu, hEq1⟩
        let y : ↥S := ⟨Sum.inr z, Finset.inr_mem_disjSum.mpr hzH⟩
        have hpre := (hC_one_iff (π (π.symm y)).val (π.symm y).val).mp (hπ (π.symm y))
        simp only [Equiv.apply_symm_apply] at hpre
        rcases hpre with ⟨_, _, hbot, _, _⟩ | ⟨z', v, hz', hv, hEq2⟩
        · cases hbot
        · cases hz'
          have hvT : v ∈ T := by
            have := (π.symm y).2
            rw [hv] at this
            exact Finset.inl_mem_disjSum.mp this
          let v' : ↥T := ⟨v, hvT⟩
          have hgu : g v' = u := by
            have h1 : π ⟨Sum.inl v'.val, Finset.inl_mem_disjSum.mpr v'.2⟩ = y := by
              have : ⟨Sum.inl v'.val, Finset.inl_mem_disjSum.mpr v'.2⟩ = π.symm y := Subtype.ext hv.symm
              rw [this, Equiv.apply_symm_apply]
            have h2 := hg_spec v'
            rw [h1, hpu] at h2
            exact Subtype.ext (Sum.inl.inj h2.symm)
          have hσu : σ_inv.symm u = v' := by
            rw [← hgu]
            exact σ_inv.symm_apply_apply v'
          refine ⟨u, ?_⟩
          rw [hσu]
          exact Prod.ext hEq1.symm hEq2
      · rintro ⟨u, rfl⟩
        let v' : ↥T := σ_inv.symm u
        have hgv : g v' = u := σ_inv.apply_symm_apply u
        rcases hmap_inl v' with ⟨z, hzH, hpz, hEq2⟩
        rcases hmap_inr z hzH with ⟨w, hpw, hEq1⟩
        have hwu : w = u := by
          have h1 : π ⟨Sum.inl v'.val, Finset.inl_mem_disjSum.mpr v'.2⟩ =
              ⟨Sum.inr z, Finset.inr_mem_disjSum.mpr hzH⟩ := Subtype.ext hpz
          have h2 := hg_spec v'
          rw [h1, hpw] at h2
          have : w = g v' := Subtype.ext (Sum.inl.inj h2)
          rw [this, hgv]
        refine ⟨z, hzH, Prod.ext ?_ hEq2⟩
        rw [← hEq1, hwu]
    · rintro ⟨σ, hσ⟩
      have hpair_mem : ∀ u : ↥T, ∃ z : E, z ∈ H ∧ (z : Fin n × Fin n) = (u.val, (σ u).val) :=
        fun u => (hσ (u.val, (σ u).val)).mpr ⟨u, rfl⟩
      let edgeOf : ↥T → E := fun u => Classical.choose (hpair_mem u)
      have hedge_mem : ∀ u : ↥T, edgeOf u ∈ H := fun u => (Classical.choose_spec (hpair_mem u)).1
      have hedge_val : ∀ u : ↥T, (edgeOf u).val = (u.val, (σ u).val) := fun u => (Classical.choose_spec (hpair_mem u)).2
      have hsrc_mem : ∀ z : E, z ∈ H → ∃ u : ↥T, (z : Fin n × Fin n) = (u.val, (σ u).val) :=
        fun z hzH => (hσ z.val).mp ⟨z, hzH, rfl⟩
      let toFun : ↥S → ↥S := fun x =>
        match hx : x.val with
        | Sum.inl v =>
          have hvT : v ∈ T := Finset.inl_mem_disjSum.mp (hx ▸ x.2)
          let u : ↥T := σ.symm ⟨v, hvT⟩
          ⟨Sum.inr (edgeOf u), Finset.inr_mem_disjSum.mpr (hedge_mem u)⟩
        | Sum.inr z =>
          have hzH : z ∈ H := Finset.inr_mem_disjSum.mp (hx ▸ x.2)
          let u : ↥T := Classical.choose (hsrc_mem z hzH)
          ⟨Sum.inl u.val, Finset.inl_mem_disjSum.mpr u.2⟩
      have hto_inl : ∀ (x : ↥S) (v : Fin n) (hx : x.val = Sum.inl v),
          (toFun x).val = Sum.inr (edgeOf (σ.symm ⟨v, Finset.inl_mem_disjSum.mp (hx ▸ x.2)⟩)) := by
        intro x v hx
        cases x with
        | mk val mem =>
          dsimp only at hx
          subst hx
          rfl
      have hto_inr : ∀ (x : ↥S) (z : E) (hx : x.val = Sum.inr z),
          (toFun x).val = Sum.inl (Classical.choose (hsrc_mem z (Finset.inr_mem_disjSum.mp (hx ▸ x.2)))).val := by
        intro x z hx
        cases x with
        | mk val mem =>
          dsimp only at hx
          subst hx
          rfl
      have hto_inj : Function.Injective toFun := by
        intro x₁ x₂ hEq
        have hval := congrArg Subtype.val hEq
        cases hx1 : x₁.val with
        | inl v₁ =>
          cases hx2 : x₂.val with
          | inl v₂ =>
            rw [hto_inl x₁ v₁ hx1, hto_inl x₂ v₂ hx2] at hval
            have he_eq := Sum.inr.inj hval
            have hv_eq := congrArg (fun e : E => e.val.2) he_eq
            simp only [hedge_val, Equiv.apply_symm_apply] at hv_eq
            exact Subtype.ext (by rw [hx1, hx2, hv_eq])
          | inr z₂ =>
            rw [hto_inl x₁ v₁ hx1, hto_inr x₂ z₂ hx2] at hval
            cases hval
        | inr z₁ =>
          cases hx2 : x₂.val with
          | inl v₂ =>
            rw [hto_inr x₁ z₁ hx1, hto_inl x₂ v₂ hx2] at hval
            cases hval
          | inr z₂ =>
            rw [hto_inr x₁ z₁ hx1, hto_inr x₂ z₂ hx2] at hval
            have hu_eq : Classical.choose (hsrc_mem z₁ (Finset.inr_mem_disjSum.mp (hx1 ▸ x₁.2))) =
                Classical.choose (hsrc_mem z₂ (Finset.inr_mem_disjSum.mp (hx2 ▸ x₂.2))) :=
              Subtype.ext (Sum.inl.inj hval)
            have h1 := Classical.choose_spec (hsrc_mem z₁ (Finset.inr_mem_disjSum.mp (hx1 ▸ x₁.2)))
            have h2 := Classical.choose_spec (hsrc_mem z₂ (Finset.inr_mem_disjSum.mp (hx2 ▸ x₂.2)))
            have hz_eq : z₁ = z₂ := Subtype.ext (by rw [h1, h2, hu_eq])
            exact Subtype.ext (by rw [hx1, hx2, hz_eq])
      let π : Equiv.Perm ↥S := Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hto_inj)
      refine ⟨π, fun x => ?_⟩
      change C (toFun x).val x.val = 1
      rw [hC_one_iff]
      cases hx : x.val with
      | inl v =>
        right
        let hvT : v ∈ T := Finset.inl_mem_disjSum.mp (hx ▸ x.2)
        let u : ↥T := σ.symm ⟨v, hvT⟩
        refine ⟨edgeOf u, v, hto_inl x v hx, rfl, ?_⟩
        rw [hedge_val]
        simp [u]
      | inr z =>
        left
        let hzH : z ∈ H := Finset.inr_mem_disjSum.mp (hx ▸ x.2)
        let u : ↥T := Classical.choose (hsrc_mem z hzH)
        refine ⟨u.val, z, hto_inr x z hx, rfl, ?_⟩
        have hz_spec := Classical.choose_spec (hsrc_mem z hzH)
        exact (congrArg Prod.fst hz_spec).symm
  rw [Matrix.det_apply]
  change (∑ π : Equiv.Perm ↥S, (Equiv.Perm.sign π : ℤ) • ∏ i : ↥S, M (π i) i) ^ 2 = _
  simp_rw [zsmul_eq_mul, hprod_val]
  by_cases hex : ∃ σ : Equiv.Perm ↥T, ∀ e : Fin n × Fin n,
      (∃ z ∈ H, (z : Fin n × Fin n) = e) ↔ ∃ u : ↥T, e = (u.val, (σ u).val)
  · rw [if_pos hex]
    rcases hiff.mpr hex with ⟨π₀, hπ₀⟩
    rw [Finset.sum_eq_single π₀]
    · rw [if_pos hπ₀, mul_one]
      exact PEqualNP.Outside.L_lib_2662.sign_sq π₀
    · intro π _ hne
      have hnot : ¬ ∀ i : ↥S, M (π i) i = 1 := fun h => hne (huniq π π₀ h hπ₀)
      rw [if_neg hnot, mul_zero]
    · intro h; exact absurd (Finset.mem_univ π₀) h
  · rw [if_neg hex]
    have hnone : ∀ π : Equiv.Perm ↥S, ¬ ∀ i : ↥S, M (π i) i = 1 :=
      fun π h => hex (hiff.mp ⟨π, h⟩)
    have hzero : (∑ π : Equiv.Perm ↥S, ((Equiv.Perm.sign π : ℤ) : K) *
        if ∀ i : ↥S, M (π i) i = 1 then (1 : K) else 0) = 0 := by
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [if_neg (hnone π), mul_zero]
    rw [hzero]
    simp
