import W10UnivariateSzDeg3Dag.Specs
import W10UnivariateSzDeg3Dag.FinsetZeroFilterCardLeNatDegreeWitness
import W10UnivariateSzDeg3Dag.NatDegreeBoundTransitivityAdapter
import W10UnivariateSzDeg3Dag.NatCardToRealUpperCastAdapter
import W10UnivariateSzDeg3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Polynomial ℝ) (S : Finset ℝ),
    P ≠ 0 → Polynomial.natDegree P ≤ 3 →
    ((S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card : ℝ) ≤ (3 : ℝ)

example : target_conjecture = W10UnivariateSzDeg3Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10UnivariateSzDeg3Dag.ReductionGate.reduction_gate_ok
    W10UnivariateSzDeg3Dag.FinsetZeroFilterCardLeNatDegreeWitness.zero_card_le_natdeg_ok
    W10UnivariateSzDeg3Dag.NatDegreeBoundTransitivityAdapter.natdeg_trans_ok
    W10UnivariateSzDeg3Dag.NatCardToRealUpperCastAdapter.nat_to_real_cast_ok

end SharpBounds
