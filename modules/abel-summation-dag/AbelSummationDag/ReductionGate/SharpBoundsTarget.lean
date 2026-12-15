import AbelSummationDag.Specs
import Mathlib.Tactic.Linarith
namespace AbelSummationDag.ReductionGate
open AbelSummationDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro initial byParts _ n a b
  induction n with
  | zero => simp [(initial a).1]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => partialSumSeq a k * (b (k + 1) - b k)), ih]
    linarith only [byParts a b n]
#print axioms reduction_gate_ok
end AbelSummationDag.ReductionGate
