import KantorovichCauchyRevDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace KantorovichCauchyRevDag.ReductionGate


theorem reduction_gate_ok : KantorovichCauchyRevDag.Specs.ReductionGateSpec := by
  intro _ reciprocal quadratic n lam w m M _ hm hmM hμ hw hsum
  have hn : 0 ≤ ∑ i, w i * lam i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hm.le.trans (hμ i).1)
  exact (mul_le_mul_of_nonneg_left (reciprocal n lam w m M hm hμ hw hsum) hn).trans
    (quadratic _ m M hm (hm.trans_le hmM))

end KantorovichCauchyRevDag.ReductionGate
