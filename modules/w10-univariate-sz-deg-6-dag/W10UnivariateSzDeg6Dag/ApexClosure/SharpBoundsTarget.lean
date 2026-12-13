import W10UnivariateSzDeg6Dag.Specs
import W10UnivariateSzDeg6Dag.FinsetZeroFilterCardLeNatDegreeWitness
import W10UnivariateSzDeg6Dag.NatDegreeBoundTransitivityAdapter
import W10UnivariateSzDeg6Dag.NatCardToRealUpperCastAdapter
import W10UnivariateSzDeg6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Polynomial ℝ) (S : Finset ℝ),
    P ≠ 0 → Polynomial.natDegree P ≤ 6 →
    ((S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card : ℝ) ≤ (6 : ℝ)

example : target_conjecture = W10UnivariateSzDeg6Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10UnivariateSzDeg6Dag.ReductionGate.reduction_gate_ok
    W10UnivariateSzDeg6Dag.FinsetZeroFilterCardLeNatDegreeWitness.zero_card_le_natdeg_ok
    W10UnivariateSzDeg6Dag.NatDegreeBoundTransitivityAdapter.natdeg_trans_ok
    W10UnivariateSzDeg6Dag.NatCardToRealUpperCastAdapter.nat_to_real_cast_ok

end SharpBounds
