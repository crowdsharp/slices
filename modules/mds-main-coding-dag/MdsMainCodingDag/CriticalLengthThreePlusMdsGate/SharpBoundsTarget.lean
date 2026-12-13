import MdsMainCodingDag.Specs

namespace MdsMainCodingDag.CriticalLengthThreePlusMdsGate

open Specs

theorem critical_length_mds_gate_ok : CriticalLengthThreePlusMdsGateSpec := by
  intro htwo _ htruncate htail F _ _ n k G hodd hk hcard hG
  by_cases h : k = 2
  · subst k
    exact htwo F n G hG
  by_contra! hn
  obtain ⟨H, hH⟩ := htruncate F n (Fintype.card F + 2) k G (by omega) hG
  exact htail F k H hodd (by omega) hcard hH

#print axioms critical_length_mds_gate_ok

end MdsMainCodingDag.CriticalLengthThreePlusMdsGate
