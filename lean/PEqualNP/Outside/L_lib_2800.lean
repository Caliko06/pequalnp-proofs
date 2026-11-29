import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic.SplitIfs

namespace PEqualNP.Outside.L_lib_2800

def siteF (k p : Nat) : (Fin k × Fin k) ⊕ (Bool × Fin p × Fin k) →
    {uv : Fin (2*k+2*p+3) × Fin (2*k+2*p+3) // uv.1 < uv.2}
  | .inl (i, j) => ⟨(⟨3+i.val, by omega⟩, ⟨3+k+j.val, by omega⟩), by show 3+i.val < 3+k+j.val; omega⟩
  | .inr (false, t, i) => ⟨(⟨3+i.val, by omega⟩, ⟨3+2*k+t.val, by omega⟩), by show 3+i.val < 3+2*k+t.val; omega⟩
  | .inr (true, t, j) => ⟨(⟨3+k+j.val, by omega⟩, ⟨3+2*k+p+t.val, by omega⟩), by show 3+k+j.val < 3+2*k+p+t.val; omega⟩

theorem siteF_fst (k p : Nat) (z : (Fin k × Fin k) ⊕ (Bool × Fin p × Fin k)) :
    3 ≤ (siteF k p z).val.1.val := by
  rcases z with ⟨i, j⟩ | ⟨_ | _, t, i⟩ <;> simp only [siteF] <;> omega

theorem siteF_inj (k p : Nat) : Function.Injective (siteF k p) := by
  rintro (⟨i, j⟩ | ⟨_ | _, t, i⟩) (⟨i', j'⟩ | ⟨_ | _, t', i'⟩) h <;>
    simp only [siteF, Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at h <;>
    first
    | (exfalso; omega)
    | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, true_and]; omega)

def forced (k p a b : Nat) : Prop :=
  b < 3 ∨ ((a = 1 ∨ a = 2) ∧ 3+2*k ≤ b ∧ b < 3+2*k+p) ∨ ((a = 0 ∨ a = 1) ∧ 3+2*k+p ≤ b) ∨
    (a = 2 ∧ 3 ≤ b ∧ b < 3+k) ∨ (a = 0 ∧ 3+k ≤ b ∧ b < 3+2*k)

open Classical in
noncomputable def colorN (k p : Nat) (A B : Nat → Prop) (v : Nat) : Nat :=
  if v < 3 then v else if v < 3+k then (if A (v-3) then 1 else 0) else
    if v < 3+2*k then (if B (v-3-k) then 1 else 2) else if v < 3+2*k+p then 0 else 2

theorem colorN_lt (k p : Nat) (A B : Nat → Prop) (v : Nat) : colorN k p A B v < 3 := by
  unfold colorN; split_ifs <;> omega

theorem forced_ok (k p : Nat) (A B : Nat → Prop) (a b : Nat) (hab : a < b)
    (hf : forced k p a b) : colorN k p A B a ≠ colorN k p A B b := by
  unfold forced at hf; unfold colorN; split_ifs <;> omega

open Classical in
theorem colorN_x (k p : Nat) (A B : Nat → Prop) (i : Nat) (hi : i < k) :
    colorN k p A B (3+i) = if A i then 1 else 0 := by
  unfold colorN
  rw [if_neg (by omega), if_pos (by omega), show 3+i-3 = i by omega]

open Classical in
theorem colorN_y (k p : Nat) (A B : Nat → Prop) (j : Nat) (hj : j < k) :
    colorN k p A B (3+k+j) = if B j then 1 else 2 := by
  unfold colorN
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 3+k+j-3-k = j by omega]

theorem colorN_a (k p : Nat) (A B : Nat → Prop) (t : Nat) (ht : t < p) :
    colorN k p A B (3+2*k+t) = 0 := by
  unfold colorN
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem colorN_b (k p : Nat) (A B : Nat → Prop) (t : Nat) :
    colorN k p A B (3+2*k+p+t) = 2 := by
  unfold colorN
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end PEqualNP.Outside.L_lib_2800

open PEqualNP.Outside.L_lib_2800 in
theorem PEqualNP.Outside.L_lib_2800 : (∀ k p : Nat, 2 ≤ k → 0 < p →
  let V := Fin (2*k+2*p+3)
  let E := {uv : V × V // uv.1 < uv.2}
  let Key := (Fin k × Fin k) ⊕ (Bool × Fin p × Fin k)
  ∃ (site : Key ↪ E) (base : E → Bool), ∀ release : E → Bool,
    (∀ e, (∀ z, site z ≠ e) → release e = base e) →
    ((∃ color : V → Fin 3, ∀ e : E,
        release e = true ∨ color e.val.1 ≠ color e.val.2) ↔
      ∀ i j : Fin k, release (site (.inl (i,j))) = true ∨
        (∀ t : Fin p, release (site (.inr (false,t,i))) = true) ∨
        (∀ t : Fin p, release (site (.inr (true,t,j))) = true))) := by
  intro k p hk hp
  dsimp only
  classical
  refine ⟨⟨siteF k p, siteF_inj k p⟩,
    fun e => if forced k p e.val.1.val e.val.2.val then false else true, ?_⟩
  intro release hrel
  simp only [Function.Embedding.coeFn_mk]
  have nsite : ∀ e : {uv : Fin (2*k+2*p+3) × Fin (2*k+2*p+3) // uv.1 < uv.2},
      e.val.1.val < 3 → ∀ z, siteF k p z ≠ e := by
    intro e he z hz
    have := siteF_fst k p z
    rw [hz] at this
    omega
  constructor
  · rintro ⟨color, hc⟩ i j
    by_contra hneg
    simp only [not_or, not_forall, Bool.not_eq_true] at hneg
    obtain ⟨h0, ⟨t, ht⟩, ⟨t', ht'⟩⟩ := hneg
    have key : ∀ (a b : Nat) (ha : a < 2*k+2*p+3) (hb : b < 2*k+2*p+3) (hab : a < b),
        a < 3 → forced k p a b → color ⟨a, ha⟩ ≠ color ⟨b, hb⟩ := by
      intro a b ha hb hab h3 hf
      rcases hc ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩ with h | h
      · exfalso
        rw [hrel _ (nsite _ h3)] at h
        simp only [if_pos hf] at h
        exact Bool.false_ne_true h
      · exact h
    have s1 := (hc (siteF k p (.inl (i, j)))).resolve_left (by rw [h0]; exact Bool.false_ne_true)
    have s2 := (hc (siteF k p (.inr (false, t, i)))).resolve_left (by rw [ht]; exact Bool.false_ne_true)
    have s3 := (hc (siteF k p (.inr (true, t', j)))).resolve_left (by rw [ht']; exact Bool.false_ne_true)
    simp only [siteF] at s1 s2 s3
    have f01 := key 0 1 (by omega) (by omega) (by omega) (by omega) (by unfold forced; omega)
    have f02 := key 0 2 (by omega) (by omega) (by omega) (by omega) (by unfold forced; omega)
    have f12 := key 1 2 (by omega) (by omega) (by omega) (by omega) (by unfold forced; omega)
    have fa1 := key 1 (3+2*k+t.val) (by omega) (by omega) (by omega) (by omega) (by unfold forced; omega)
    have fa2 := key 2 (3+2*k+t.val) (by omega) (by omega) (by omega) (by omega) (by unfold forced; omega)
    have fx2 := key 2 (3+i.val) (by omega) (by omega) (by omega) (by omega) (by unfold forced; omega)
    have fb0 := key 0 (3+2*k+p+t'.val) (by omega) (by omega) (by omega) (by omega) (by unfold forced; omega)
    have fb1 := key 1 (3+2*k+p+t'.val) (by omega) (by omega) (by omega) (by omega) (by unfold forced; omega)
    have fy0 := key 0 (3+k+j.val) (by omega) (by omega) (by omega) (by omega) (by unfold forced; omega)
    omega
  · intro hR
    let A : Nat → Prop := fun a => ∃ t : Fin p, ∃ h : a < k,
      release (siteF k p (.inr (false, t, ⟨a, h⟩))) = false
    let B : Nat → Prop := fun b => ∃ t : Fin p, ∃ h : b < k,
      release (siteF k p (.inr (true, t, ⟨b, h⟩))) = false
    refine ⟨fun v => ⟨colorN k p A B v.val, colorN_lt k p A B v.val⟩, ?_⟩
    intro e
    by_cases hr : release e = true
    · exact Or.inl hr
    right
    simp only [Bool.not_eq_true] at hr
    intro hcol
    simp only [Fin.mk.injEq] at hcol
    by_cases hs : ∃ z, siteF k p z = e
    · obtain ⟨z, rfl⟩ := hs
      rcases z with ⟨i, j⟩ | ⟨_ | _, t, i⟩
      · simp only [siteF] at hcol
        rw [colorN_x k p A B i.val i.isLt, colorN_y k p A B j.val j.isLt] at hcol
        rcases hR i j with h | h | h
        · rw [hr] at h; exact Bool.false_ne_true h
        · have hA : ¬ A i.val := by
            rintro ⟨t, hi, ht⟩
            have := h t
            rw [ht] at this
            exact Bool.false_ne_true this
          rw [if_neg hA] at hcol
          split_ifs at hcol <;> omega
        · have hB : ¬ B j.val := by
            rintro ⟨t, hj, ht⟩
            have := h t
            rw [ht] at this
            exact Bool.false_ne_true this
          rw [if_neg hB] at hcol
          split_ifs at hcol <;> omega
      · have hA : A i.val := ⟨t, i.isLt, hr⟩
        simp only [siteF] at hcol
        rw [colorN_x k p A B i.val i.isLt, colorN_a k p A B t.val t.isLt, if_pos hA] at hcol
        omega
      · have hB : B i.val := ⟨t, i.isLt, hr⟩
        simp only [siteF] at hcol
        rw [colorN_y k p A B i.val i.isLt, colorN_b k p A B t.val, if_pos hB] at hcol
        omega
    · have hb := hrel e (fun z hz => hs ⟨z, hz⟩)
      rw [hr] at hb
      dsimp only at hb
      have hf : forced k p e.val.1.val e.val.2.val := by
        by_contra hnf
        rw [if_neg hnf] at hb
        exact Bool.false_ne_true hb
      exact forced_ok k p A B _ _ e.property hf hcol
