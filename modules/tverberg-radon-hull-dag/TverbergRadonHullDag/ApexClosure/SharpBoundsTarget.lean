/- CrowdSharp Constructive Sub-DAG Sink Module: `TverbergRadonHullDag.ApexClosure`
   Role: Top-level .olean assembly sink importing TverbergRadonHullDag building blocks to close summit-tverberg-radon-convex-hull-partition
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import TverbergRadonHullDag.Specs
import TverbergRadonHullDag.DimZeroTverbergSingletonEliminator
import TverbergRadonHullDag.RadonTwoPartConvexHullEliminator
import TverbergRadonHullDag.GeneralSarkariaTverbergPartitionWitness
import TverbergRadonHullDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d r : ℕ) (pts : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ),
    2 ≤ r →
    ∃ (part : Fin ((r - 1) * (d + 1) + 1) → Fin r)
      (w : Fin ((r - 1) * (d + 1) + 1) → ℝ)
      (x_star : Fin d → ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∀ q : Fin r, (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i) = 1) ∧
      (∀ q : Fin r, ∀ j : Fin d,
        (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i * pts i j) = x_star j)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `TverbergRadonHullDag.*` modules:
theorem target_theorem : target_conjecture :=
  TverbergRadonHullDag.ReductionGate.reduction_gate_ok
    TverbergRadonHullDag.DimZeroTverbergSingletonEliminator.dim_zero_tverberg_ok
    TverbergRadonHullDag.RadonTwoPartConvexHullEliminator.radon_two_part_ok
    TverbergRadonHullDag.GeneralSarkariaTverbergPartitionWitness.sarkaria_tverberg_ok

#print axioms target_theorem

end SharpBounds
