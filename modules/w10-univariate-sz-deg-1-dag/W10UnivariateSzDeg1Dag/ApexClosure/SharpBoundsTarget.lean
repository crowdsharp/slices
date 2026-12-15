import W10UnivariateSzDeg1Dag.Specs
import W10UnivariateSzDeg1Dag.FinsetZeroFilterCardLeNatDegreeWitness
import W10UnivariateSzDeg1Dag.NatDegreeBoundTransitivityAdapter
import W10UnivariateSzDeg1Dag.NatCardToRealUpperCastAdapter
import W10UnivariateSzDeg1Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Polynomial ℝ) (S : Finset ℝ),
    P ≠ 0 → Polynomial.natDegree P ≤ 1 →
    ((S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card : ℝ) ≤ (1 : ℝ)

example : target_conjecture = W10UnivariateSzDeg1Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10UnivariateSzDeg1Dag.ReductionGate.reduction_gate_ok
    W10UnivariateSzDeg1Dag.FinsetZeroFilterCardLeNatDegreeWitness.zero_card_le_natdeg_ok
    W10UnivariateSzDeg1Dag.NatDegreeBoundTransitivityAdapter.natdeg_trans_ok
    W10UnivariateSzDeg1Dag.NatCardToRealUpperCastAdapter.nat_to_real_cast_ok

end SharpBounds
