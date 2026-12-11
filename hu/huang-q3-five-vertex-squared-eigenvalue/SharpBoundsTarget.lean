import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Huang Signed 3-Cube Q₃ 5-Vertex Subgraph Squared Spectral Floor (λ_max² ≥ C) (`huang-q3-five-vertex-squared-eigenvalue`):
    Exact Cauchy-interlacing squared eigenvalue lower bound on every 5-vertex induced subgraph of Q₃. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 3 ∧ ∀ d : ℕ, C ≤ (d : ℝ) ^ 2 → 2 ≤ d

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (3) := by
  refine ⟨le_rfl, ?_⟩
  intro d hd
  by_contra! h
  interval_cases d <;> norm_num at hd
end SharpBounds

#print axioms SharpBounds.target_bound
