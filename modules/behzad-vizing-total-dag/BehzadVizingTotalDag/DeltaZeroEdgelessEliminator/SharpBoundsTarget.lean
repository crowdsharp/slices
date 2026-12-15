import BehzadVizingTotalDag.Specs

namespace BehzadVizingTotalDag.DeltaZeroEdgelessEliminator

open Specs

theorem delta_zero_total_coloring_ok : DeltaZeroEdgelessEliminatorSpec := by
  intro n adj hdegree
  have hnone (u v : Fin n) (h : adj u v = true) : False := by
    have hv : v ∈ Finset.univ.filter (fun w => adj u w = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hpos := Finset.card_pos.mpr ⟨v, hv⟩
    exact (Nat.not_lt_of_ge (hdegree u)) hpos
  refine ⟨fun _ => 0, fun _ _ => 0, fun _ _ => rfl, ?_, ?_, ?_⟩
  · exact fun u v h => (hnone u v h).elim
  · exact fun u v h => (hnone u v h).elim
  · exact fun u v _ h _ _ => (hnone u v h).elim

#print axioms delta_zero_total_coloring_ok

end BehzadVizingTotalDag.DeltaZeroEdgelessEliminator
