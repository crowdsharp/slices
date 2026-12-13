/- CrowdSharp Constructive Sub-DAG Sink Module: `JohnsonLindenstraussDag.ApexClosure`
   Role: Top-level .olean assembly sink importing JohnsonLindenstraussDag building blocks to close summit-johnson-lindenstrauss-projection
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import JohnsonLindenstraussDag.Specs
import JohnsonLindenstraussDag.UnitDifferenceScalingAdapter
import JohnsonLindenstraussDag.RademacherUnitVectorConcentrationWitness
import JohnsonLindenstraussDag.UnionBoundRademacherJlExistenceWitness
import JohnsonLindenstraussDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n D k : ℕ) (X : Fin n → (Fin D → ℝ)) (ε : ℝ),
    2 ≤ n → 1 ≤ D → 1 ≤ k → 0 < ε → ε < (1 / 2 : ℝ) →
    (24 * Real.log (n : ℝ)) / (ε ^ 2) ≤ (k : ℝ) →
    ∃ A : Fin k → Fin D → ℝ,
      ∀ u v : Fin n,
        (1 - ε) * (∑ j : Fin D, (X u j - X v j) ^ 2) ≤
          (∑ i : Fin k, (∑ j : Fin D, A i j * (X u j - X v j)) ^ 2) ∧
        (∑ i : Fin k, (∑ j : Fin D, A i j * (X u j - X v j)) ^ 2) ≤
          (1 + ε) * (∑ j : Fin D, (X u j - X v j) ^ 2)

theorem target_theorem : target_conjecture :=
  JohnsonLindenstraussDag.ReductionGate.reduction_gate_ok
    JohnsonLindenstraussDag.UnitDifferenceScalingAdapter.unit_diff_scaling_jl_ok
    JohnsonLindenstraussDag.RademacherUnitVectorConcentrationWitness.rademacher_unit_conc_ok
    JohnsonLindenstraussDag.UnionBoundRademacherJlExistenceWitness.union_bound_jl_exist_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
