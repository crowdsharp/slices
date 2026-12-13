import TuzaTriangleCoverDag.Specs

open scoped Classical

namespace TuzaTriangleCoverDag.FivePlusVerticesTriangleTuzaGate


theorem five_plus_tuza_gate_ok : TuzaTriangleCoverDag.Specs.FivePlusVerticesTriangleTuzaGateSpec := by
  intro emptyCase _ small tail n adj diag sym
  have result : ∃ P C, Specs.IsEdgeDisjointTriPacking n adj P ∧
      Specs.IsTriangleEdgeCover n adj C ∧ C.card ≤ 2 * P.card := by
    by_cases hn : n ≤ 4
    · exact small n adj hn diag sym
    by_cases tri : ∃ a b c : Fin n, a < b ∧ b < c ∧ adj a b = true ∧ adj b c = true ∧ adj a c = true
    · exact tail n adj (by omega) diag sym tri
    · exact emptyCase n adj fun a b c ha hb h => tri ⟨a, b, c, ha, hb, h.1, h.2.1, h.2.2⟩
  obtain ⟨P, C, hP, hC, hsize⟩ := result
  exact ⟨P, C, hP.1, hP.2, hC.1, hC.2, hsize⟩

end TuzaTriangleCoverDag.FivePlusVerticesTriangleTuzaGate
