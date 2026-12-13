import ListEdgeColoringDag.Specs
import Mathlib.Data.Finset.Max

namespace ListEdgeColoringDag.ZeroAndOneChromaticIndexListEliminator

open Specs

private def pick (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

theorem zero_one_list_edge_ok : ZeroAndOneChromaticIndexListEliminatorSpec := by
  intro n K adj L hK _ hsym ⟨c, hc, hproper⟩ hsize
  refine ⟨fun u v => pick (L u v), ?_, ?_⟩
  · intro u v hadj
    refine ⟨congrArg pick (hsym u v).2, ?_⟩
    have hlt := (hc u v hadj).2
    have hcard := hsize u v hadj
    have hs : (L u v).Nonempty := Finset.card_pos.mp (by omega)
    simpa only [pick, dite_eq_left hs] using Finset.min'_mem (L u v) hs
  · intro u v w hv hw hne
    have hcv := (hc u v hv).2
    have hcw := (hc u w hw).2
    exact (hproper u v w hv hw hne (by omega)).elim

#print axioms zero_one_list_edge_ok

end ListEdgeColoringDag.ZeroAndOneChromaticIndexListEliminator
