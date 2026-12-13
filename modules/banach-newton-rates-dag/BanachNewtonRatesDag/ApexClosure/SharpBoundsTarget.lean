/- CrowdSharp Constructive Sub-DAG Sink Module: `BanachNewtonRatesDag.ApexClosure`
   Role: Top-level .olean assembly sink importing BanachNewtonRatesDag building blocks to close summit-banach-kantorovich-iterative-rates
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import BanachNewtonRatesDag.Specs
import BanachNewtonRatesDag.EuclideanFinTriangleAdapter
import BanachNewtonRatesDag.BanachAPosterioriResidualWitness
import BanachNewtonRatesDag.NewtonQuadraticConvergenceWitness
import BanachNewtonRatesDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (d : ℕ) (q : ℝ) (T : (Fin d → ℝ) → (Fin d → ℝ)) (x : ℕ → (Fin d → ℝ)) (x_star : Fin d → ℝ),
    0 ≤ q → q < 1 →
    (∀ u v : Fin d → ℝ, Real.sqrt (∑ i : Fin d, (T u i - T v i) ^ 2) ≤ q * Real.sqrt (∑ i : Fin d, (u i - v i) ^ 2)) →
    T x_star = x_star →
    (∀ k : ℕ, x (k + 1) = T (x k)) →
    ∀ k : ℕ, 1 ≤ k →
      Real.sqrt (∑ i : Fin d, (x k i - x_star i) ^ 2) ≤
        (q / (1 - q)) * Real.sqrt (∑ i : Fin d, (x k i - x (k - 1) i) ^ 2)) ∧
  (∀ (M m x_star : ℝ) (f df : ℝ → ℝ) (x : ℕ → ℝ),
    0 < M → 0 < m → f x_star = 0 →
    (∀ u : ℝ, m ≤ |df u| ∧ |f u - f x_star - df u * (u - x_star)| ≤ (M / 2) * ((u - x_star) ^ 2)) →
    (∀ k : ℕ, x (k + 1) = x k - f (x k) / df (x k)) →
    ∀ k : ℕ, (M / (2 * m)) * |x k - x_star| ≤ ((M / (2 * m)) * |x 0 - x_star|) ^ (2 ^ k))

theorem target_theorem : target_conjecture :=
  BanachNewtonRatesDag.ReductionGate.reduction_gate_ok
    BanachNewtonRatesDag.BanachAPosterioriResidualWitness.banach_aposteriori_ok
    BanachNewtonRatesDag.NewtonQuadraticConvergenceWitness.newton_quad_rate_ok

#print axioms target_theorem

end SharpBounds
