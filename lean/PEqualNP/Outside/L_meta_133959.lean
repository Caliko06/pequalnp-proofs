import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_133959 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563429 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [5, 18]⟩], 19⟩, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
