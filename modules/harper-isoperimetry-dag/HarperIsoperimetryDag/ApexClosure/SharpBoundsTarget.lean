/- CrowdSharp Constructive Sub-DAG Sink Module: `HarperIsoperimetryDag.ApexClosure`
   Role: Top-level .olean assembly sink importing HarperIsoperimetryDag building blocks to close summit-harper-hypercube-vertex-isoperimetry
   Toolchain: leanprover/lean4:v4.36.0 (kernel checked at trust zero)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import HarperIsoperimetryDag.Specs
import HarperIsoperimetryDag.HammingBallVolumeAdapter
import HarperIsoperimetryDag.SimplicialOrderAdapter
import HarperIsoperimetryDag.SimplicialCompressionWitness
import HarperIsoperimetryDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d r : ℕ) (A : Finset (Fin d → Bool)),
    r < d →
    (∑ j ∈ Finset.range (r + 1), Nat.choose d j) ≤ A.card →
    let Nplus := Finset.univ.filter (fun y : Fin d → Bool =>
      y ∈ A ∨ ∃ x ∈ A, (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).card = 1)
    (∑ j ∈ Finset.range (r + 2), Nat.choose d j) ≤ Nplus.card

example : target_conjecture = HarperIsoperimetryDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  HarperIsoperimetryDag.ReductionGate.reduction_gate_ok
    HarperIsoperimetryDag.HammingBallVolumeAdapter.hamming_ball_volume_ok
    HarperIsoperimetryDag.SimplicialOrderAdapter.simplicial_order_nesting_ok
    HarperIsoperimetryDag.SimplicialCompressionWitness.simplicial_compression_ok

end SharpBounds
