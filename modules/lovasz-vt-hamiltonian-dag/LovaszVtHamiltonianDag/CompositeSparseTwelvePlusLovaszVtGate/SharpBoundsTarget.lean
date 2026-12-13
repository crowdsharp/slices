import LovaszVtHamiltonianDag.Specs

namespace LovaszVtHamiltonianDag.CompositeSparseTwelvePlusLovaszVtGate

open Specs

theorem composite_12plus_vt_gate_ok : CompositeSparseTwelvePlusLovaszVtGateSpec := by
  classical
  intro hd hp hs htail n adj hn hloop hsym hconn htrans
  by_cases hn11 : n ≤ 11
  · exact hs n adj hn hn11 hloop hsym hconn htrans
  by_cases hnp : Nat.Prime n
  · exact hp n adj hnp hloop hsym hconn htrans
  by_cases hdeg : ∀ u : Fin n, n - 1 ≤ 2 * (Finset.univ.filter
      (fun v : Fin n => adj u v = true)).card
  · exact hd n adj hn hloop hsym htrans hdeg
  obtain ⟨u, hu⟩ := not_forall.mp hdeg
  exact htail n adj (by omega) hnp ⟨u, lt_of_not_ge hu⟩ hloop hsym hconn htrans

#print axioms composite_12plus_vt_gate_ok

end LovaszVtHamiltonianDag.CompositeSparseTwelvePlusLovaszVtGate
