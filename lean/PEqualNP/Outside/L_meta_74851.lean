import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74851

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [8, 2]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.and, [0, 17]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.or, [19, 23]⟩, ⟨GateOp.not, [24]⟩, ⟨GateOp.or, [25, 7]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.and, [26, 27]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106211 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74851

theorem PEqualNP.Outside.L_meta_74851 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106211 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74851.C0, PEqualNP.Outside.L_meta_74851.m0, PEqualNP.Outside.L_meta_74851.r0, by decide, PEqualNP.Outside.L_meta_74851.e0⟩
