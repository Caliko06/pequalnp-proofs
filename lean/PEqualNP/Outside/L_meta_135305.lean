import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135305 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444623132825223939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 13]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
    (by decide +kernel)
