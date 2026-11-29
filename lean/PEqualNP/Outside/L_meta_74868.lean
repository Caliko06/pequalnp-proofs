import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74868

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [10, 18]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.and, [20, 21]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.and, [25, 23]⟩], 26⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28108527 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74868

theorem PEqualNP.Outside.L_meta_74868 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28108527 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74868.C0, PEqualNP.Outside.L_meta_74868.m0, PEqualNP.Outside.L_meta_74868.r0, by decide, PEqualNP.Outside.L_meta_74868.e0⟩
