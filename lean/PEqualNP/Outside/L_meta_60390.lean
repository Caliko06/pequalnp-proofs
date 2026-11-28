import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60390_aux

open PEqualNP.CircuitLowerBounds

def D : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem legal : PEqualNP.MetaComplexity.FanInTwo D := by
  simp [PEqualNP.MetaComplexity.FanInTwo, D]

end PEqualNP.Outside.L_meta_60390_aux

open PEqualNP.Outside.L_meta_60390_aux in
theorem PEqualNP.Outside.L_meta_60390 : (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (10 : Nat).testBit t.val ∧
    w.getD q.val false = (44 : Nat).testBit t.val ∧
    w.getD r.val false = (51 : Nat).testBit t.val) := by
  exact ⟨D, ⟨13, by decide⟩, ⟨10, by decide⟩, ⟨9, by decide⟩, legal, by decide, by decide, by decide, by decide⟩
