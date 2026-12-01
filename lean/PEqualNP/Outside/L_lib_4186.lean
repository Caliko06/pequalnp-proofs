import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4186

open Finset

def bit (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 27, 36, 38, 39, 42, 45, 46, 47, 52, 54, 58, 62, 65, 69, 73, 75, 80, 81, 82, 85, 88, 89, 91, 100, 101, 102, 103, 105, 107, 109, 110, 111, 113, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

def Hull (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod 3,
    (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit 3 (p i)) = bit 3 (x i)

def coef (p : Fin 7 → Bool) : ZMod 3 :=
  ([2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List (ZMod 3)).getD (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0) 0

def pt : Fin 7 → Bool := ![true, true, false, false, false, false, false]

theorem out_hull : Hull pt := ⟨coef, by decide +kernel, by decide +kernel⟩

theorem out_not : pt ∉ rel := by decide +kernel

end PEqualNP.Outside.L_lib_4186

theorem PEqualNP.Outside.L_lib_4186 : (
    ¬ (let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 27, 36, 38, 39, 42, 45, 46, 47, 52, 54, 58, 62, 65, 69, 73, 75, 80, 81, 82, 85, 88, 89, 91, 100, 101, 102, 103, 105, 107, 109, 110, 111, 113, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel)) := by
  intro h
  have e : @Finset.filter (Fin 7 → Bool) (fun x => PEqualNP.Outside.L_lib_4186.Hull x)
      (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4186.Hull x)) Finset.univ = PEqualNP.Outside.L_lib_4186.rel := h
  have hm : PEqualNP.Outside.L_lib_4186.pt ∈ @Finset.filter (Fin 7 → Bool) (fun x => PEqualNP.Outside.L_lib_4186.Hull x)
      (fun x => Classical.propDecidable (PEqualNP.Outside.L_lib_4186.Hull x)) Finset.univ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact PEqualNP.Outside.L_lib_4186.out_hull
  rw [e] at hm
  exact PEqualNP.Outside.L_lib_4186.out_not hm
