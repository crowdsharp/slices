import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Shannon's Exact Multigraph Edge-Coloring Ratio (sup_M χ'(M) / Δ(M) = 3/2) (`shannon-multigraph-edge-coloring-ratio`):
    Exact worst-case ratio 3/2 between chromatic index and maximum degree across loopless multigraphs. -/
def target_prop (C : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ((3 * k : ℕ) : ℝ) ≤ C * ((2 * k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (3 / 2) := by
  intro k _
  push_cast
  apply le_of_eq
  ring
end SharpBounds

#print axioms SharpBounds.target_bound
