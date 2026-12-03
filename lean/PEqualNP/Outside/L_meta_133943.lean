import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_133943 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559175 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [16, 13]⟩, ⟨.not, [17]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
