import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74797

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [16, 0]⟩, ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.or, [19, 23]⟩, ⟨GateOp.not, [24]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983914 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74797

theorem PEqualNP.Outside.L_meta_74797 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983914 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74797.C0, PEqualNP.Outside.L_meta_74797.m0, PEqualNP.Outside.L_meta_74797.r0, by decide, PEqualNP.Outside.L_meta_74797.e0⟩
