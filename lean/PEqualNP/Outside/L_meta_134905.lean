import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134905 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16498317479160823903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 11]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩
    (by decide +kernel)
