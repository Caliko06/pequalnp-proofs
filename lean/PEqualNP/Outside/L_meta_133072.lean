import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133072

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133072

theorem PEqualNP.Outside.L_meta_133072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158444209209262986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133072.witness,
   by simp [PEqualNP.Outside.L_meta_133072.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
