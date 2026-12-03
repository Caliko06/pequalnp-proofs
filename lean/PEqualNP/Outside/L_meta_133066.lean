import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133066

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133066

theorem PEqualNP.Outside.L_meta_133066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12460519710899603897 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133066.witness,
   by simp [PEqualNP.Outside.L_meta_133066.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
