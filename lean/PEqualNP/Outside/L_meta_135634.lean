import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135634 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746719149628850176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
