import WegnerPlanarSquareDag.Specs

open scoped Classical

namespace WegnerPlanarSquareDag.HighOrderCyclicPlanarWegnerGate


theorem cyclic_planar_wegner_gate_ok : WegnerPlanarSquareDag.Specs.HighOrderCyclicPlanarWegnerGateSpec := by
  intro small degreeTwo tail n d G hd planar maxDeg
  by_cases hn : n ≤ Specs.wegnerBound d
  · exact small n d G hd hn
  by_cases high : ∃ v : Fin n, 3 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card
  · exact tail n d G hd (lt_of_not_ge hn) planar high maxDeg
  · apply degreeTwo n d G hd
    intro v
    by_contra! h
    exact high ⟨v, by omega⟩

end WegnerPlanarSquareDag.HighOrderCyclicPlanarWegnerGate
