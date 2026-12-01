import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4168

open Finset

def bit (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 6, 8, 9, 10, 12, 14, 19, 20, 22, 23, 28, 30, 33, 35, 40, 41, 43, 44, 49, 51, 53, 54, 55, 57, 59, 61, 62, 65, 66, 68, 70, 72, 73, 74, 76, 78, 83, 84, 86, 87, 92, 94, 97, 99, 104, 105, 107, 108, 113, 115, 117, 118, 119, 121, 123, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))

def Hull (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod 3,
    (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit 3 (p i)) = bit 3 (x i)

def coef (p : Fin 7 → Bool) : ZMod 3 :=
  ([0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List (ZMod 3)).getD (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0) 0

def pt : Fin 7 → Bool := ![false, false, false, false, false, false, false]

theorem out_hull : Hull pt := ⟨coef, by decide +kernel, by decide +kernel⟩

theorem out_not : pt ∉ rel := by decide +kernel

end PEqualNP.Outside.L_lib_4168

theorem PEqualNP.Outside.L_lib_4168 : (
    ¬ (let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 6, 8, 9, 10, 12, 14, 19, 20, 22, 23, 28, 30, 33, 35, 40, 41, 43, 44, 49, 51, 53, 54, 55, 57, 59, 61, 62, 65, 66, 68, 70, 72, 73, 74, 76, 78, 83, 84, 86, 87, 92, 94, 97, 99, 104, 105, 107, 108, 113, 115, 117, 118, 119, 121, 123, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel)) := by
  intro h
  have e : @Finset.filter (Fin 7 → Bool) (fun x => PEqualNP.Outside.L_lib_4168.Hull x)
      (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4168.Hull x)) Finset.univ = PEqualNP.Outside.L_lib_4168.rel := h
  have hm : PEqualNP.Outside.L_lib_4168.pt ∈ @Finset.filter (Fin 7 → Bool) (fun x => PEqualNP.Outside.L_lib_4168.Hull x)
      (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4168.Hull x)) Finset.univ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact PEqualNP.Outside.L_lib_4168.out_hull
  rw [e] at hm
  exact PEqualNP.Outside.L_lib_4168.out_not hm
