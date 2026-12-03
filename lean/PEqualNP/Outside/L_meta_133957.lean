import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_133957 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563425 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨⟨[⟨.or, [1, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [5, 16]⟩], 17⟩, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
