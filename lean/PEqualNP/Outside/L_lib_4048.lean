import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4048

open Finset

def bit (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 6, 7, 9, 10, 11, 17, 18, 21, 22, 29, 30, 33, 34, 35, 42, 43, 49, 50, 77, 78, 84, 85, 92, 93, 94, 97, 98, 105, 106, 109, 110, 116, 117, 118, 120, 121, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))

def Hull (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod 3,
    (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit 3 (p i)) = bit 3 (x i)

def coef (p : Fin 7 → Bool) : ZMod 3 :=
  ([0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List (ZMod 3)).getD (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0) 0

def pt : Fin 7 → Bool := ![false, false, false, false, false, false, false]

theorem out_hull : Hull pt := ⟨coef, by decide +kernel, by decide +kernel⟩

theorem out_not : pt ∉ rel := by decide +kernel

end PEqualNP.Outside.L_lib_4048

theorem PEqualNP.Outside.L_lib_4048 : (
    ¬ (let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 6, 7, 9, 10, 11, 17, 18, 21, 22, 29, 30, 33, 34, 35, 42, 43, 49, 50, 77, 78, 84, 85, 92, 93, 94, 97, 98, 105, 106, 109, 110, 116, 117, 118, 120, 121, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel)) := by
  intro h
  have e : @Finset.filter (Fin 7 → Bool) (fun x => PEqualNP.Outside.L_lib_4048.Hull x)
      (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4048.Hull x)) Finset.univ = PEqualNP.Outside.L_lib_4048.rel := h
  have hm : PEqualNP.Outside.L_lib_4048.pt ∈ @Finset.filter (Fin 7 → Bool) (fun x => PEqualNP.Outside.L_lib_4048.Hull x)
      (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4048.Hull x)) Finset.univ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact PEqualNP.Outside.L_lib_4048.out_hull
  rw [e] at hm
  exact PEqualNP.Outside.L_lib_4048.out_not hm
