import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Cases
import Mathlib.Tactic.DefEqTransformations

namespace PEqualNP.Outside.L_lib_2721

lemma mobius {k : ℕ} (d e : Finset (Fin k) → ℚ)
    (h : ∀ V, (d V = 0 ∧ e V = 0) ∨ ∑ W ∈ V.powerset, d W = ∑ W ∈ V.powerset, e W) :
    ∀ V, d V = e V := by
  intro V
  induction' hn : V.card using Nat.strong_induction_on with n ih generalizing V
  rcases h V with ⟨h1, h2⟩ | hs
  · rw [h1, h2]
  · have hV : V ∈ V.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl V)
    rw [← Finset.add_sum_erase _ d hV, ← Finset.add_sum_erase _ e hV] at hs
    have : ∑ W ∈ V.powerset.erase V, d W = ∑ W ∈ V.powerset.erase V, e W := by
      apply Finset.sum_congr rfl
      intro W hW
      rw [Finset.mem_erase, Finset.mem_powerset] at hW
      have hlt : W.card < n :=
        hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hW.2, hW.1⟩)
      exact ih W.card hlt W rfl
    linarith

end PEqualNP.Outside.L_lib_2721

theorem PEqualNP.Outside.L_lib_2721 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop),
  (∀ i, 0 < w i) → (∀ i, R i i) → (∀ i j z, R i j → R j z → R i z) →
  (∀ i j, R i j → β i = β j) →
  let S := Finset (Fin k)
  let h := fun i => (x i : ℚ) + β i * (w i : ℚ)
  let agrees := fun (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ) =>
    let price := fun (t : ℚ) (X : S) =>
      ((X.sum x : ℕ) : ℚ) + (((Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u : ℕ) : ℚ) +
        t * ((X.sum w : ℕ) : ℚ)
    let menu := fun (t : ℚ) (X : S) => (∀ i, t < β i → i ∈ X) ∧
      (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)
    ∀ t X, ((∀ Y, price t X ≤ price t Y) ↔ menu t X) ∧
      (menu t X → price t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t-β i))
  let close := fun T : S => Finset.univ.filter
    (fun j => ∃ i ∈ T, β i < β j ∨ R i j)
  ∀ (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ), agrees l N u →
    ∀ U : S,
      (((Finset.univ.filter (fun a => (N a).Nonempty ∧ close (N a) = U)).sum u : ℕ) : ℚ) =
        (Finset.univ.filter (fun i => close {i} = U)).sum h) := by
  intro k c x w β R hw hrefl htrans hβ S h agrees close l N u hag U
  letI inst : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hmem : ∀ (T : Finset (Fin k)) j, j ∈ close T ↔ ∃ i ∈ T, β i < β j ∨ R i j := by
    intro T j; simp [close]
  have hsub : ∀ T : Finset (Fin k), T ⊆ close T := by
    intro T i hi; rw [hmem]; exact ⟨i, hi, Or.inr (hrefl i)⟩
  have hcc : ∀ T : Finset (Fin k), close (close T) ⊆ close T := by
    intro T j hj
    rw [hmem] at hj ⊢
    obtain ⟨i, hi, hij⟩ := hj
    rw [hmem] at hi
    obtain ⟨i', hi', hi'i⟩ := hi
    refine ⟨i', hi', ?_⟩
    rcases hi'i with h1 | h1 <;> rcases hij with h2 | h2
    · left; linarith
    · left; rw [← hβ i j h2]; exact h1
    · left; rw [hβ i' i h1]; exact h2
    · right; exact htrans _ _ _ h1 h2
  obtain ⟨pen, hpen⟩ : ∃ pen : Finset (Fin k) → ℕ,
      ∀ X, pen X = (Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u := ⟨_, fun _ => rfl⟩
  have hA : ∀ (t : ℚ) (X : Finset (Fin k)), (∀ i, t < β i → i ∈ X) →
      (∀ i, β i < t → i ∉ X) → (∀ i j, R i j → i ∈ X → j ∈ X) →
      ((pen X : ℕ) : ℚ) = (c : ℚ) - ∑ i ∈ X, h i := by
    intro t X h1 h2 h3
    have hm := (hag t X).2 ⟨h1, h2, h3⟩
    dsimp only at hm
    rw [← hpen X] at hm
    have hz : ∑ i, (w i : ℚ) * min 0 (t - β i) = ∑ i ∈ X, (w i : ℚ) * (t - β i) := by
      calc ∑ i, (w i : ℚ) * min 0 (t - β i) = ∑ i ∈ X, (w i : ℚ) * min 0 (t - β i) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ X)
            intro i _ hi
            have : β i ≤ t := not_lt.mp (fun hlt => hi (h1 i hlt))
            rw [min_eq_left (by linarith)]; ring
        _ = ∑ i ∈ X, (w i : ℚ) * (t - β i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have : t ≤ β i := not_lt.mp (fun hlt => h2 i hlt hi)
            rw [min_eq_right (by linarith)]
    have e : ∑ i ∈ X, (w i : ℚ) * (t - β i) =
        t * ∑ i ∈ X, (w i : ℚ) - ∑ i ∈ X, β i * (w i : ℚ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have cx : ((X.sum x : ℕ) : ℚ) = ∑ i ∈ X, (x i : ℚ) := Nat.cast_sum _ _
    have cw : ((X.sum w : ℕ) : ℚ) = ∑ i ∈ X, (w i : ℚ) := Nat.cast_sum _ _
    have eh : ∑ i ∈ X, h i = ∑ i ∈ X, (x i : ℚ) + ∑ i ∈ X, β i * (w i : ℚ) :=
      Finset.sum_add_distrib
    rw [hz, cx, cw, e] at hm
    rw [eh]
    linarith
  have hclosed : ∀ X : Finset (Fin k), close X ⊆ X →
      ((pen X : ℕ) : ℚ) = (c : ℚ) - ∑ i ∈ X, h i := by
    intro X hX
    rcases X.eq_empty_or_nonempty with hne | hne
    · subst hne
      refine hA (∑ i, |β i|) ∅ ?_ ?_ ?_
      · intro i hi
        exfalso
        have h1 : |β i| ≤ ∑ j, |β j| :=
          Finset.single_le_sum (f := fun j => |β j|) (fun j _ => abs_nonneg (β j))
            (Finset.mem_univ i)
        have := le_abs_self (β i)
        linarith
      · intro i _ hi; simp at hi
      · intro i j _ hi; simp at hi
    · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image X β hne
      refine hA (β i0) X ?_ ?_ ?_
      · intro i hlt
        exact hX ((hmem X i).mpr ⟨i0, hi0, Or.inl hlt⟩)
      · intro i hlt hi
        exact absurd (hmin i hi) (not_le.mpr hlt)
      · intro i j hR hi
        exact hX ((hmem X j).mpr ⟨i, hi, Or.inr hR⟩)
  have hcl_sub : ∀ X T : Finset (Fin k), close X ⊆ X → T ⊆ X → close T ⊆ X := by
    intro X T hX hT j hj
    rw [hmem] at hj
    obtain ⟨i, hi, hij⟩ := hj
    exact hX ((hmem X j).mpr ⟨i, hT hi, hij⟩)
  have key := PEqualNP.Outside.L_lib_2721.mobius
    (fun V => ((∑ a ∈ Finset.univ.filter (fun a => (N a).Nonempty ∧ close (N a) = V), u a : ℕ) : ℚ))
    (fun V => ∑ i ∈ Finset.univ.filter (fun i => close {i} = V), h i) ?_ U
  · exact key
  intro V
  beta_reduce
  by_cases hV : close V ⊆ V
  · right
    have hd : ∑ W ∈ V.powerset,
        ∑ a ∈ Finset.univ.filter (fun a => (N a).Nonempty ∧ close (N a) = W), u a =
        ∑ a ∈ Finset.univ.filter (fun a => (N a).Nonempty ∧ N a ⊆ V), u a := by
      have hmaps : ∀ a ∈ Finset.univ.filter (fun a => (N a).Nonempty ∧ N a ⊆ V),
          (fun a => close (N a)) a ∈ V.powerset := by
        intro a ha
        rw [Finset.mem_filter] at ha
        exact Finset.mem_powerset.mpr (hcl_sub V (N a) hV ha.2.2)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps u]
      apply Finset.sum_congr rfl
      intro W hW
      rw [Finset.mem_powerset] at hW
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        intro j hj
        have := hsub (N a) hj
        rw [h2] at this
        exact hW this
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    have he : ∑ W ∈ V.powerset, ∑ i ∈ Finset.univ.filter (fun i => close {i} = W), h i =
        ∑ i ∈ V, h i := by
      have hmaps : ∀ i ∈ V, (fun i => close {i}) i ∈ V.powerset := by
        intro i hi
        exact Finset.mem_powerset.mpr (hcl_sub V {i} hV (Finset.singleton_subset_iff.mpr hi))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps h]
      apply Finset.sum_congr rfl
      intro W hW
      rw [Finset.mem_powerset] at hW
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h2
        refine ⟨?_, h2⟩
        have := hsub {i} (Finset.mem_singleton_self i)
        rw [h2] at this
        exact hW this
      · intro h2
        exact h2.2
    have hp0 := hclosed ∅ (by
      intro j hj
      rw [hmem] at hj
      obtain ⟨i, hi, _⟩ := hj
      simp at hi)
    rw [Finset.sum_empty] at hp0
    have hpV := hclosed V hV
    have hsplit : pen ∅ =
        ∑ a ∈ Finset.univ.filter (fun a => (N a).Nonempty ∧ N a ⊆ V), u a + pen V := by
      rw [hpen, hpen, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rcases (N a).eq_empty_or_nonempty with he0 | hne
      · rw [he0]
        simp
        intro hc
        exact absurd (Finset.empty_subset V) hc
      · have h3 : ¬ N a ⊆ ∅ := fun h' => hne.ne_empty (Finset.subset_empty.mp h')
        by_cases h1 : N a ⊆ V
        · simp [h1, h3, hne]
        · simp [h1, h3, hne]
    have hq : ((pen ∅ : ℕ) : ℚ) =
        ((∑ a ∈ Finset.univ.filter (fun a => (N a).Nonempty ∧ N a ⊆ V), u a : ℕ) : ℚ) +
          ((pen V : ℕ) : ℚ) := by
      rw [hsplit, Nat.cast_add]
    rw [← Nat.cast_sum, hd, he]
    linarith
  · left
    constructor
    · have hz : ∀ a ∈ Finset.univ.filter (fun a => (N a).Nonempty ∧ close (N a) = V),
          u a = 0 := by
        intro a ha
        rw [Finset.mem_filter] at ha
        exfalso
        apply hV
        rw [← ha.2.2]
        exact hcc (N a)
      rw [Finset.sum_eq_zero hz, Nat.cast_zero]
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_filter] at hi
      exfalso
      apply hV
      rw [← hi.2]
      exact hcc {i}
