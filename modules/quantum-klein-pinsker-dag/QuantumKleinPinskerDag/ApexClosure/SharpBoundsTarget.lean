/- CrowdSharp Constructive Sub-DAG Sink Module: `QuantumKleinPinskerDag.ApexClosure`
   Role: Top-level .olean assembly sink importing QuantumKleinPinskerDag building blocks to close summit-quantum-klein-pinsker-entropy
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import QuantumKleinPinskerDag.Specs
import QuantumKleinPinskerDag.OrthonormalOverlapDoublyStochasticWitness
import QuantumKleinPinskerDag.LogConcavityPinchedSpectrumWitness
import QuantumKleinPinskerDag.ClassicalPositivePinskerBridgeWitness
import QuantumKleinPinskerDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (U V : Fin n → (Fin n → ℝ)) (p q : Fin n → ℝ),
    (∀ i k : Fin n, (∑ r : Fin n, U i r * U k r) = if i = k then 1 else 0) →
    (∀ j k : Fin n, (∑ r : Fin n, V j r * V k r) = if j = k then 1 else 0) →
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) →
    (∑ i : Fin n, p i = 1) →
    (∑ j : Fin n, q j = 1) →
    (((1 / 2 : ℝ) * ∑ i : Fin n, |p i - ∑ j : Fin n, ((∑ r : Fin n, U i r * V j r) ^ 2) * q j|) ^ 2) ≤
      (1 / 2 : ℝ) * ((∑ i : Fin n, p i * Real.log (p i)) -
        ∑ i : Fin n, ∑ j : Fin n, p i * ((∑ r : Fin n, U i r * V j r) ^ 2) * Real.log (q j))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `QuantumKleinPinskerDag.*` modules:
theorem target_theorem : target_conjecture :=
  QuantumKleinPinskerDag.ReductionGate.reduction_gate_ok
    QuantumKleinPinskerDag.OrthonormalOverlapDoublyStochasticWitness.orthonormal_overlap_ds_ok
    QuantumKleinPinskerDag.LogConcavityPinchedSpectrumWitness.log_concavity_pinch_ok
    QuantumKleinPinskerDag.ClassicalPositivePinskerBridgeWitness.classical_pos_pinsker_ok

#print axioms target_theorem

end SharpBounds
