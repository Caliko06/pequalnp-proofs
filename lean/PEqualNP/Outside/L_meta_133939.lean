import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_133939 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495845 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨⟨[⟨.or, [0, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.not, [15]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
