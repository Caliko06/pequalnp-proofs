import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135514 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375493133757512442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
