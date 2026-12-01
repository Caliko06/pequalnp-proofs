import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4304

open Finset

def bit (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))

def Hull (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod 2,
    (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit 2 (p i)) = bit 2 (x i)

def coef (p : Fin 7 → Bool) : ZMod 2 :=
  ([1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List (ZMod 2)).getD (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0) 0

def pt : Fin 7 → Bool := ![true, false, false, false, false, false, false]

theorem out_hull : Hull pt := ⟨coef, by decide +kernel, by decide +kernel⟩

theorem out_not : pt ∉ rel := by decide +kernel

end PEqualNP.Outside.L_lib_4304

theorem PEqualNP.Outside.L_lib_4304 : (
    ¬ (let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel)) := by
  intro h
  have e : @Finset.filter (Fin 7 → Bool) (fun x => PEqualNP.Outside.L_lib_4304.Hull x)
      (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4304.Hull x)) Finset.univ = PEqualNP.Outside.L_lib_4304.rel := h
  have hm : PEqualNP.Outside.L_lib_4304.pt ∈ @Finset.filter (Fin 7 → Bool) (fun x => PEqualNP.Outside.L_lib_4304.Hull x)
      (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4304.Hull x)) Finset.univ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact PEqualNP.Outside.L_lib_4304.out_hull
  rw [e] at hm
  exact PEqualNP.Outside.L_lib_4304.out_not hm
