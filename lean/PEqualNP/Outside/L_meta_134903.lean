import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6004392189847724032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
    (by decide +kernel)
