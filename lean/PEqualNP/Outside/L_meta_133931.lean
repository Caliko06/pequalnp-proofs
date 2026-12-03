import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_133931 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494787 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [17, 4]⟩, ⟨.not, [16]⟩, ⟨.and, [19, 18]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
