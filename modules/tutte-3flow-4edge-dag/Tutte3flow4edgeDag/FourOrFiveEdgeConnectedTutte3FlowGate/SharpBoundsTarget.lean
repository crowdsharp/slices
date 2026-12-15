import Tutte3flow4edgeDag.Specs

namespace Tutte3flow4edgeDag.FourOrFiveEdgeConnectedTutte3FlowGate

open Tutte3flow4edgeDag.Specs

theorem four_five_ec_tutte3_gate_ok :
    FourOrFiveEdgeConnectedTutte3FlowGateSpec := by
  classical
  intro base _ high residual n G hn hfour
  have hlarge : 5 ≤ n := by
    by_contra! h
    exact base.1 n G hn (by omega) hfour
  by_cases heven : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card % 2 = 0
  · exact base.2 n G hn heven
  by_cases hsix : ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
      6 ≤ (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card
  · exact high n G hn hsix
  · push Not at hsix heven
    obtain ⟨S, hS, hc, hlt⟩ := hsix
    obtain ⟨u, hu⟩ := heven
    exact residual n G hlarge hfour ⟨S, hS, hc, by omega⟩ ⟨u, by omega⟩

#print axioms four_five_ec_tutte3_gate_ok

end Tutte3flow4edgeDag.FourOrFiveEdgeConnectedTutte3FlowGate
