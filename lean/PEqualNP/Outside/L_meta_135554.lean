import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379640875057746417 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 13]⟩, ⟨.not, [6]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩
    (by decide +kernel)
