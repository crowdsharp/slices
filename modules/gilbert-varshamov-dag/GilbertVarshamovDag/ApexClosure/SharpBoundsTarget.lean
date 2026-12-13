/- CrowdSharp Constructive Sub-DAG Sink Module: `GilbertVarshamovDag.ApexClosure`
   Role: Top-level .olean assembly sink importing GilbertVarshamovDag building blocks to close summit-gilbert-varshamov-linear-codes
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import GilbertVarshamovDag.Specs
import GilbertVarshamovDag.QaryHammingBallCardinalityWitness
import GilbertVarshamovDag.MaximalCodeRadiusCoveringWitness
import GilbertVarshamovDag.CoveringBallsUnionCardAdapter
import GilbertVarshamovDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (q n d : ℕ),
    2 ≤ q → 1 ≤ n → 1 ≤ d → d ≤ n →
    ∃ C : Finset (Fin n → Fin q),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) ∧
      q ^ n ≤ C.card * ∑ r ∈ Finset.range d, (Nat.choose n r) * ((q - 1) ^ r)

theorem target_theorem : target_conjecture :=
  GilbertVarshamovDag.ReductionGate.reduction_gate_ok
    GilbertVarshamovDag.QaryHammingBallCardinalityWitness.qary_hamming_ball_card_ok
    GilbertVarshamovDag.MaximalCodeRadiusCoveringWitness.maximal_code_covering_ok
    GilbertVarshamovDag.CoveringBallsUnionCardAdapter.covering_balls_union_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
