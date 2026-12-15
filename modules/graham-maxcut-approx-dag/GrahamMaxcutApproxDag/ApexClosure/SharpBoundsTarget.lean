/- CrowdSharp Constructive Sub-DAG Sink Module: `GrahamMaxcutApproxDag.ApexClosure`
   Role: Top-level .olean assembly sink importing GrahamMaxcutApproxDag building blocks to close summit-graham-scheduling-maxcut-approx
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import GrahamMaxcutApproxDag.Specs
import GrahamMaxcutApproxDag.GrahamMakespanBottleneckWitness
import GrahamMaxcutApproxDag.DistinctPairHalfCutsIdentityAdapter
import GrahamMaxcutApproxDag.WeightedMaxCutHalfExpectationWitness
import GrahamMaxcutApproxDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (m n : ℕ) (p start : Fin n → ℝ) (j_last : Fin n) (OPT : ℝ),
    1 ≤ m → 1 ≤ n →
    (∀ j : Fin n, 0 ≤ p j ∧ p j ≤ OPT) →
    ((∑ j : Fin n, p j) ≤ (m : ℝ) * OPT) →
    ((m : ℝ) * start j_last ≤ ∑ j ∈ Finset.univ.erase j_last, p j) →
    (∀ j : Fin n, start j + p j ≤ start j_last + p j_last) →
    ∀ j : Fin n, start j + p j ≤ (2 - (1 : ℝ) / (m : ℝ)) * OPT) ∧
  (∀ (n : ℕ) (w : Fin n → Fin n → ℝ),
    (∀ u v : Fin n, 0 ≤ w u v ∧ w u v = w v u) →
    (∀ u : Fin n, w u u = 0) →
    ∃ S : Fin n → Bool,
      (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, w u v) ≤
        ∑ u : Fin n, ∑ v : Fin n, (if S u ≠ S v then w u v else 0))

theorem target_theorem : target_conjecture :=
  GrahamMaxcutApproxDag.ReductionGate.reduction_gate_ok
    GrahamMaxcutApproxDag.GrahamMakespanBottleneckWitness.graham_makespan_ok
    GrahamMaxcutApproxDag.WeightedMaxCutHalfExpectationWitness.weighted_maxcut_half_ok

#print axioms target_theorem

end SharpBounds
