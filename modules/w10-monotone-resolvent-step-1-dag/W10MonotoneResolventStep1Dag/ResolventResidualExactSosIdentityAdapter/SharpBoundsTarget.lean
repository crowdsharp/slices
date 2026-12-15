import W10MonotoneResolventStep1Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace W10MonotoneResolventStep1Dag.ResolventResidualExactSosIdentityAdapter


theorem resolvent_sos_id_ok : W10MonotoneResolventStep1Dag.Specs.ResolventResidualExactSosIdentityAdapterSpec := by
  intro d a b
  simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end W10MonotoneResolventStep1Dag.ResolventResidualExactSosIdentityAdapter
