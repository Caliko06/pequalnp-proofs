import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74716

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.and, [19, 22]⟩, ⟨GateOp.not, [23]⟩, ⟨GateOp.and, [24, 21]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958315 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74716

theorem PEqualNP.Outside.L_meta_74716 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958315 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74716.C0, PEqualNP.Outside.L_meta_74716.m0, PEqualNP.Outside.L_meta_74716.r0, by decide, PEqualNP.Outside.L_meta_74716.e0⟩
