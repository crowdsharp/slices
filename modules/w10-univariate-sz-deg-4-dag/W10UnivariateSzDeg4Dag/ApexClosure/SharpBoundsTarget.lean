/- CrowdSharp Constructive Sub-DAG Sink Module: `W10UnivariateSzDeg4Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10UnivariateSzDeg4Dag building blocks to close summit-w10-schwartz-zippel-univariate-soundness-deg-4
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10UnivariateSzDeg4Dag.Specs
import W10UnivariateSzDeg4Dag.FinsetZeroFilterCardLeNatDegreeWitness
import W10UnivariateSzDeg4Dag.NatDegreeBoundTransitivityAdapter
import W10UnivariateSzDeg4Dag.NatCardToRealUpperCastAdapter
import W10UnivariateSzDeg4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (P : Polynomial ℝ) (S : Finset ℝ),
    P ≠ 0 → Polynomial.natDegree P ≤ 4 →
    ((S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card : ℝ) ≤ (4 : ℝ)

theorem target_theorem : target_conjecture :=
  W10UnivariateSzDeg4Dag.ReductionGate.reduction_gate_ok
    W10UnivariateSzDeg4Dag.FinsetZeroFilterCardLeNatDegreeWitness.zero_card_le_natdeg_ok
    W10UnivariateSzDeg4Dag.NatDegreeBoundTransitivityAdapter.natdeg_trans_ok
    W10UnivariateSzDeg4Dag.NatCardToRealUpperCastAdapter.nat_to_real_cast_ok

#print axioms target_theorem

end SharpBounds
