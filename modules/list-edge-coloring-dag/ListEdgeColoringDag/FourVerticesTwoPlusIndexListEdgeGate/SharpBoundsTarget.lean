import ListEdgeColoringDag.Specs

namespace ListEdgeColoringDag.FourVerticesTwoPlusIndexListEdgeGate

open Specs

theorem four_vertices_list_edge_gate_ok : FourVerticesTwoPlusIndexListEdgeGateSpec := by
  intro hK _ hn htail n K adj L hloop hsym hproper hsize
  by_cases hK1 : K ≤ 1
  · exact hK n K adj L hK1 hloop hsym hproper hsize
  by_cases hn3 : n ≤ 3
  · exact hn n K adj L hn3 hloop hsym hproper hsize
  exact htail n K adj L (by omega) (by omega) hloop hsym hproper hsize

#print axioms four_vertices_list_edge_gate_ok

end ListEdgeColoringDag.FourVerticesTwoPlusIndexListEdgeGate
