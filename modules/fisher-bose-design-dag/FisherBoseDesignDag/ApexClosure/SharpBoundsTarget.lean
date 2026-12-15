/- CrowdSharp Constructive Sub-DAG Sink Module: `FisherBoseDesignDag.ApexClosure`
   Role: Top-level .olean assembly sink importing FisherBoseDesignDag building blocks to close summit-fisher-bose-block-design-rank
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import FisherBoseDesignDag.Specs
import FisherBoseDesignDag.BoseIncidenceQuadraticFormIdentityWitness
import FisherBoseDesignDag.BoseRowsLinearlyIndependentWitness
import FisherBoseDesignDag.RealRowSpaceRankBoundAdapter
import FisherBoseDesignDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (v b lam : ℕ) (M : Fin v → Fin b → ℕ),
    2 ≤ v → 1 ≤ lam →
    (∀ i : Fin v, ∀ j : Fin b, M i j = 0 ∨ M i j = 1) →
    (∀ i : Fin v, lam < ∑ j : Fin b, M i j) →
    (∀ i₁ i₂ : Fin v, i₁ ≠ i₂ → ∑ j : Fin b, (M i₁ j) * (M i₂ j) = lam) →
    v ≤ b

theorem target_theorem : target_conjecture :=
  FisherBoseDesignDag.ReductionGate.reduction_gate_ok
    FisherBoseDesignDag.BoseIncidenceQuadraticFormIdentityWitness.bose_quad_form_id_ok
    FisherBoseDesignDag.BoseRowsLinearlyIndependentWitness.bose_rows_lin_indep_ok
    FisherBoseDesignDag.RealRowSpaceRankBoundAdapter.real_row_rank_cap_ok

#print axioms target_theorem

end SharpBounds
