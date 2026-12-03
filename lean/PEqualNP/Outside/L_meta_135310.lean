import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12289403716989911168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
    (by decide +kernel)
