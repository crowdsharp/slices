/- CrowdSharp Constructive Sub-DAG Sink Module: `FanoDataProcessingDag.ApexClosure`
   Role: Top-level .olean assembly sink importing FanoDataProcessingDag building blocks to close summit-fano-data-processing-converses
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import FanoDataProcessingDag.Specs
import FanoDataProcessingDag.PositiveLogSumInequalityWitness
import FanoDataProcessingDag.MarkovChannelKlDataProcessingWitness
import FanoDataProcessingDag.FanoEntropyErrorConverseWitness
import FanoDataProcessingDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n m : ℕ) (P Q : Fin n → ℝ) (W : Fin n → Fin m → ℝ),
    (∀ i : Fin n, 0 < P i ∧ 0 < Q i) →
    (∑ i : Fin n, P i = 1) → (∑ i : Fin n, Q i = 1) →
    (∀ (i : Fin n) (j : Fin m), 0 < W i j) →
    (∀ i : Fin n, ∑ j : Fin m, W i j = 1) →
    (∑ j : Fin m, (∑ i : Fin n, P i * W i j) * Real.log ((∑ i : Fin n, P i * W i j) / (∑ i : Fin n, Q i * W i j))) ≤
      (∑ i : Fin n, P i * Real.log (P i / Q i))) ∧
  (∀ (M : ℕ) (P : Fin M → ℝ) (i₀ : Fin M),
    2 ≤ M →
    (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    let pe := 1 - P i₀
    (- ∑ i : Fin M, P i * Real.log (P i)) ≤
      (-(1 - pe) * Real.log (1 - pe) - pe * Real.log pe) + pe * Real.log ((M : ℝ) - 1))

theorem target_theorem : target_conjecture :=
  FanoDataProcessingDag.ReductionGate.reduction_gate_ok
    FanoDataProcessingDag.MarkovChannelKlDataProcessingWitness.markov_kl_dpi_ok
    FanoDataProcessingDag.FanoEntropyErrorConverseWitness.fano_entropy_converse_ok

#print axioms target_theorem

end SharpBounds
