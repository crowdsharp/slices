import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.pde_bdgg_bernstein_dim8_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : pde_bdgg_bernstein_dim8_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pd/pde-bdgg-1969-bernstein-minimal-graph-dim-8/ (exclude .lake/) -/


/-!
# De Giorgi–Simons–Bombieri–Giusti (1965–1969) Minimal-Graph Bernstein Theorem Breakdown Dimension (n = 8)
CrowdSharp constant `pde-bdgg-1969-bernstein-minimal-graph-dim-8` (Analysis & Geometric PDEs).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `pde-bdgg-1969-bernstein-minimal-graph-dim-8`: Sergei Bernstein (1915, n=2), Fleming (1962, n=3), De Giorgi (1965, n=4), Almgren (1966, n=5), and James Simons (Ann. of Math. 1968, n ≤ 7!) proved every entire minimal graph over ℝⁿ is a flat hyperplane for n ≤ 7, before Enrico Bombieri, Ennio De Giorgi & Enrico Giusti (Invent. Math. 1969) stunned geometry by constructing a smooth non-affine entire minimal graph on ℝ⁸ asymptotic to the Simons cone x₁²+…+x₄² = x₅²+…+x₈²! -/
def pde_bdgg_bernstein_dim8_prop (C : ℝ) : Prop :=
  C = 8

theorem target_bound : pde_bdgg_bernstein_dim8_prop (8) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
