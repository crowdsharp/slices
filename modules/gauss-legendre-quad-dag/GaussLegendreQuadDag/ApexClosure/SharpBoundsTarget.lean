/- CrowdSharp Constructive Sub-DAG Sink Module: `GaussLegendreQuadDag.ApexClosure`
   Role: Top-level .olean assembly sink importing GaussLegendreQuadDag building blocks to close summit-gauss-legendre-quadrature-2n1-exactness
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import GaussLegendreQuadDag.Specs
import GaussLegendreQuadDag.MonicDivisionDegreeSubNDecompositionWitness
import GaussLegendreQuadDag.GaussQuadratureDoubleDegreeExactnessWitness
import GaussLegendreQuadDag.SquaredLagrangeWeightNonnegativityWitness
import GaussLegendreQuadDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (Pn : Polynomial ℝ) (x w : Fin n → ℝ),
      Pn.Monic → Pn.natDegree = n →
      Function.Injective x →
      (∀ i : Fin n, Pn.eval (x i) = 0) →
      (∀ q : Polynomial ℝ, q.natDegree < n → ∫ t in (-1 : ℝ)..1, (q * Pn).eval t = 0) →
      (∀ r : Polynomial ℝ, r.natDegree < n → ∫ t in (-1 : ℝ)..1, r.eval t = ∑ i : Fin n, w i * r.eval (x i)) →
      (∀ f : Polynomial ℝ, f.natDegree ≤ 2 * n - 1 →
        ∫ t in (-1 : ℝ)..1, f.eval t = ∑ i : Fin n, w i * f.eval (x i)) ∧
      (∀ i : Fin n, 0 ≤ w i)

theorem target_theorem : target_conjecture :=
  GaussLegendreQuadDag.ReductionGate.reduction_gate_ok
    GaussLegendreQuadDag.GaussQuadratureDoubleDegreeExactnessWitness.gauss_quad_2n1_exact_ok
    GaussLegendreQuadDag.SquaredLagrangeWeightNonnegativityWitness.sq_lagrange_w_nonneg_ok

#print axioms target_theorem

end SharpBounds
