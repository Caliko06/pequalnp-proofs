import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134581 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207199508257861880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩
    (by decide +kernel)
