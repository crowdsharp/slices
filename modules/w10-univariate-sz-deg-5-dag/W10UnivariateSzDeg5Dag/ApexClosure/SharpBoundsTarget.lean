import W10UnivariateSzDeg5Dag.Specs
import W10UnivariateSzDeg5Dag.FinsetZeroFilterCardLeNatDegreeWitness
import W10UnivariateSzDeg5Dag.NatDegreeBoundTransitivityAdapter
import W10UnivariateSzDeg5Dag.NatCardToRealUpperCastAdapter
import W10UnivariateSzDeg5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Polynomial ℝ) (S : Finset ℝ),
    P ≠ 0 → Polynomial.natDegree P ≤ 5 →
    ((S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card : ℝ) ≤ (5 : ℝ)

example : target_conjecture = W10UnivariateSzDeg5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W10UnivariateSzDeg5Dag.ReductionGate.reduction_gate_ok
    W10UnivariateSzDeg5Dag.FinsetZeroFilterCardLeNatDegreeWitness.zero_card_le_natdeg_ok
    W10UnivariateSzDeg5Dag.NatDegreeBoundTransitivityAdapter.natdeg_trans_ok
    W10UnivariateSzDeg5Dag.NatCardToRealUpperCastAdapter.nat_to_real_cast_ok

end SharpBounds
