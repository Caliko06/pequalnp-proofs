import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229630835428894762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
    (by decide +kernel)
