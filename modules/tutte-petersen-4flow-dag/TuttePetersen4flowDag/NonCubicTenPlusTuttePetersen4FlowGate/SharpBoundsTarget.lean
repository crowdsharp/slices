import TuttePetersen4flowDag.Specs
import Mathlib.Tactic.Push

namespace TuttePetersen4flowDag.NonCubicTenPlusTuttePetersen4FlowGate

open Specs

theorem noncubic_10plus_tutte4_gate_ok : NonCubicTenPlusTuttePetersen4FlowGateSpec := by
  intro hfour hsmall hcubic hlarge n G hn hcut hP
  by_cases hsize : n ≤ 9
  · exact hsmall.2 n G hn hsize hcut
  by_cases hconn : ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
      4 ≤ (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card
  · exact hfour n G hn hconn
  by_cases hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 3
  · exact hcubic n G hn hdeg hcut hP
  push Not at hconn hdeg
  obtain ⟨S, hne, hcard, hlt⟩ := hconn
  exact hlarge n G (by omega) hdeg ⟨S, hne, hcard, by omega⟩ hcut hP

#print axioms noncubic_10plus_tutte4_gate_ok

end TuttePetersen4flowDag.NonCubicTenPlusTuttePetersen4FlowGate
