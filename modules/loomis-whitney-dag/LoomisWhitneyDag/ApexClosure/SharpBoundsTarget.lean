/- CrowdSharp Constructive Sub-DAG Sink Module: `LoomisWhitneyDag.ApexClosure`
   Role: Top-level .olean assembly sink importing LoomisWhitneyDag building blocks to close summit-shearer-entropy-loomis-whitney
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import LoomisWhitneyDag.Specs
import LoomisWhitneyDag.DimTwoPlanarLoomisWhitneyEliminator
import LoomisWhitneyDag.DiscreteGeneralizedHolderSliceWitness
import LoomisWhitneyDag.AllDimensionsFiberInductionLoomisWhitneyWitness
import LoomisWhitneyDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d n : ℕ) (S : Finset (Fin d → Fin n)),
    2 ≤ d →
    S.card ^ (d - 1) ≤
      ∏ i : Fin d,
        (S.image (fun (x : Fin d → Fin n) (j : Fin d) => if j = i then (none : Option (Fin n)) else some (x j))).card

theorem target_theorem : target_conjecture :=
  LoomisWhitneyDag.ReductionGate.reduction_gate_ok
    LoomisWhitneyDag.DimTwoPlanarLoomisWhitneyEliminator.dim_two_loomis_whitney_ok
    LoomisWhitneyDag.DiscreteGeneralizedHolderSliceWitness.discrete_gen_holder_ok
    LoomisWhitneyDag.AllDimensionsFiberInductionLoomisWhitneyWitness.fiber_ind_loomis_whitney_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
