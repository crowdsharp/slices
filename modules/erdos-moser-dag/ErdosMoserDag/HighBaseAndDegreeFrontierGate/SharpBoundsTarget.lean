import ErdosMoserDag.Specs

open scoped Classical

namespace ErdosMoserDag.HighBaseAndDegreeFrontierGate


theorem high_base_degree_moser_gate_ok : ErdosMoserDag.Specs.HighBaseAndDegreeFrontierGateSpec := by

  intro low small grow frontier m k hm hk eqn
  by_cases lowk : k ≤ 3
  · exact low m k hm hk lowk eqn
  by_cases smallm : m ≤ 6
  · exact small m k hm smallm hk eqn
  exact (frontier m k (by omega) (by omega) (grow m k hm (by omega) eqn) eqn).elim


end ErdosMoserDag.HighBaseAndDegreeFrontierGate
