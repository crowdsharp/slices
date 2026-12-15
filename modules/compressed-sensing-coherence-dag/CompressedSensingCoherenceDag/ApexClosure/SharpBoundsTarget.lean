/- CrowdSharp Constructive Sub-DAG Sink Module: `CompressedSensingCoherenceDag.ApexClosure`
   Role: Top-level .olean assembly sink importing CompressedSensingCoherenceDag building blocks to close summit-compressed-sensing-rip-recovery
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import CompressedSensingCoherenceDag.Specs
import CompressedSensingCoherenceDag.NullspaceCoordinateCoherenceWitness
import CompressedSensingCoherenceDag.SparseSupportStrictHalfL1Witness
import CompressedSensingCoherenceDag.SupportReverseTriangleL1Adapter
import CompressedSensingCoherenceDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (m N s : ℕ) (μ : ℝ) (Φ : Fin m → Fin N → ℝ) (x y : Fin N → ℝ),
    1 ≤ s → 0 ≤ μ → (2 * (s : ℝ) - 1) * μ < 1 →
    (∀ j : Fin N, ∑ r : Fin m, (Φ r j) ^ 2 = 1) →
    (∀ j k : Fin N, j ≠ k → |∑ r : Fin m, Φ r j * Φ r k| ≤ μ) →
    ((Finset.univ.filter (fun j : Fin N => x j ≠ 0)).card ≤ s) →
    (∀ r : Fin m, (∑ j : Fin N, Φ r j * y j) = (∑ j : Fin N, Φ r j * x j)) →
    (∃ j : Fin N, y j ≠ x j) →
    (∑ j : Fin N, |x j|) < (∑ j : Fin N, |y j|)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `CompressedSensingCoherenceDag.*` modules:
theorem target_theorem : target_conjecture :=
  CompressedSensingCoherenceDag.ReductionGate.reduction_gate_ok
    CompressedSensingCoherenceDag.NullspaceCoordinateCoherenceWitness.nullspace_coord_coh_ok
    CompressedSensingCoherenceDag.SparseSupportStrictHalfL1Witness.sparse_half_l1_ok
    CompressedSensingCoherenceDag.SupportReverseTriangleL1Adapter.support_rev_triangle_ok

#print axioms target_theorem

end SharpBounds
