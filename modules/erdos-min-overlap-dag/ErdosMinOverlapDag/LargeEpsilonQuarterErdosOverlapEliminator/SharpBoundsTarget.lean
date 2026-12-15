import ErdosMinOverlapDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ErdosMinOverlapDag.LargeEpsilonQuarterErdosOverlapEliminator

theorem large_eps_overlap_ok : Specs.LargeEpsilonQuarterErdosOverlapEliminatorSpec := by
  intro quarter ε hε n A hn hA
  obtain ⟨k,hk⟩ := quarter n A hn hA
  refine ⟨k, ?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [hε]) (Nat.cast_nonneg n)).trans hk

#print axioms large_eps_overlap_ok
end ErdosMinOverlapDag.LargeEpsilonQuarterErdosOverlapEliminator
