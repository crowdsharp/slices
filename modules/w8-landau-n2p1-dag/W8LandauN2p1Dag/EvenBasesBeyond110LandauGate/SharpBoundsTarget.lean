import W8LandauN2p1Dag.Specs

open scoped Classical

namespace W8LandauN2p1Dag.EvenBasesBeyond110LandauGate

open W8LandauN2p1Dag.Specs

theorem even_beyond110_landau_gate_ok : W8LandauN2p1Dag.Specs.EvenBasesBeyond110LandauGateSpec := by
  intro hsmall hlarge N
  by_cases hn : N ≤ 110
  · exact ⟨110, hn, hsmall.2.2.2.2.2⟩
  · obtain ⟨m, hm, hp⟩ := hlarge N (by omega)
    exact ⟨2 * m, hm, hp⟩

end W8LandauN2p1Dag.EvenBasesBeyond110LandauGate
