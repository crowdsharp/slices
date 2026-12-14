import SophieGermainDag.Specs

open scoped Classical

namespace SophieGermainDag.Mod30TailSophieGermainGate


theorem mod30_tail_sg_gate_ok : SophieGermainDag.Specs.Mod30TailSophieGermainGateSpec := by

  intro _residue _mersenne pre tail N
  by_cases h : N ≤ 100000
  · exact pre N h
  · obtain ⟨p,hp,_,hq⟩ := tail N (by omega)
    exact ⟨p,hp,hq⟩


end SophieGermainDag.Mod30TailSophieGermainGate
