/- CrowdSharp Constructive Sub-DAG Sink Module: `DittertPermanentDag.ApexClosure`
   Role: Top-level .olean assembly sink importing DittertPermanentDag building blocks to close summit-dittert-permanent-birkhoff-functional
   Toolchain: leanprover/lean4:v4.36.0 (kernel checked at trust zero)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import DittertPermanentDag.Specs
import DittertPermanentDag.MarginalAmGmBoundAdapter
import DittertPermanentDag.ZeroRowColumnBoundaryAdapter
import DittertPermanentDag.PositiveMarginalsDittertWitness
import DittertPermanentDag.ReductionGate

open scoped Classical

namespace SharpBounds

noncomputable def matrixPerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sum (fun σ : Equiv.Perm (Fin n) => ∏ i : Fin n, A i (σ i))

def target_conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j : Fin n, 0 ≤ A i j) →
      (∑ i : Fin n, ∑ j : Fin n, A i j = (n : ℝ)) →
      (∏ i : Fin n, ∑ j : Fin n, A i j) +
      (∏ j : Fin n, ∑ i : Fin n, A i j) -
      matrixPerm A ≤ 2 - (Nat.factorial n : ℝ) / ((n : ℝ) ^ n)

example : target_conjecture = DittertPermanentDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  DittertPermanentDag.ReductionGate.reduction_gate_ok
    DittertPermanentDag.MarginalAmGmBoundAdapter.marginal_am_gm_ok
    DittertPermanentDag.ZeroRowColumnBoundaryAdapter.zero_row_col_boundary_ok
    DittertPermanentDag.PositiveMarginalsDittertWitness.positive_marginals_dittert_ok

end SharpBounds
