/- CrowdSharp Constructive Sub-DAG Sink Module: `LovaszLocalLemmaDag.ApexClosure`
   Role: Top-level .olean assembly sink importing LovaszLocalLemmaDag building blocks to close summit-lovasz-local-lemma-asymmetric
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import LovaszLocalLemmaDag.Specs
import LovaszLocalLemmaDag.ZeroEventsEmptyProductEliminator
import LovaszLocalLemmaDag.AvoidanceInsertProbabilitySplitAdapter
import LovaszLocalLemmaDag.SubsetConditionalRatioInductionWitness
import LovaszLocalLemmaDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (N m : ℕ) (P : Fin N → ℝ) (A : Fin m → Finset (Fin N)) (dep : Fin m → Finset (Fin m)) (x : Fin m → ℝ),
    (∀ ω : Fin N, 0 ≤ P ω) →
    (∑ ω : Fin N, P ω = 1) →
    (∀ i : Fin m, i ∉ dep i ∧ 0 ≤ x i ∧ x i < 1) →
    (∀ (i : Fin m) (S : Finset (Fin m)), i ∉ S → Disjoint S (dep i) →
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin N => ω ∈ A i ∧ ∀ j ∈ S, ω ∉ A j), P ω) ≤
      (∑ ω ∈ A i, P ω) * (∑ ω ∈ Finset.univ.filter (fun ω : Fin N => ∀ j ∈ S, ω ∉ A j), P ω)) →
    (∀ i : Fin m, (∑ ω ∈ A i, P ω) ≤ x i * ∏ j ∈ dep i, (1 - x j)) →
    (∏ i : Fin m, (1 - x i)) ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin N => ∀ i : Fin m, ω ∉ A i), P ω

theorem target_theorem : target_conjecture :=
  LovaszLocalLemmaDag.ReductionGate.reduction_gate_ok
    LovaszLocalLemmaDag.SubsetConditionalRatioInductionWitness.subset_conditional_lll_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
