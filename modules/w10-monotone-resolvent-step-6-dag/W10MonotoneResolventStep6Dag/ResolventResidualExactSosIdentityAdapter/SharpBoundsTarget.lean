import W10MonotoneResolventStep6Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace W10MonotoneResolventStep6Dag.ResolventResidualExactSosIdentityAdapter

theorem resolvent_sos_id_ok : Specs.ResolventResidualExactSosIdentityAdapterSpec := by
  intro n a b
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms resolvent_sos_id_ok
end W10MonotoneResolventStep6Dag.ResolventResidualExactSosIdentityAdapter
