import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133096

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 9]⟩, ⟨.not, [15]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133096

theorem PEqualNP.Outside.L_meta_133096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10078919450525172567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133096.witness,
   by simp [PEqualNP.Outside.L_meta_133096.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
