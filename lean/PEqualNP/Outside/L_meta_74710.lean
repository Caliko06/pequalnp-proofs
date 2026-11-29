import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74710

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [23, 21]⟩, ⟨GateOp.and, [24, 22]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955375 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74710

theorem PEqualNP.Outside.L_meta_74710 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955375 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74710.C0, PEqualNP.Outside.L_meta_74710.m0, PEqualNP.Outside.L_meta_74710.r0, by decide, PEqualNP.Outside.L_meta_74710.e0⟩
