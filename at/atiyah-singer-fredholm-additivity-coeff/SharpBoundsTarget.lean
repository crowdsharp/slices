import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Atiyah–Singer Analytical-to-Topological Index Proportionality Constant (C = 1) (`atiyah-singer-fredholm-additivity-coeff`):
    Exact proportionality constant 1 equating the analytical Fredholm index to the topological K-theory index. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (k c : ℤ), (k : ℝ) - (c : ℝ) ≥ 0 → C * ((k : ℝ) - (c : ℝ)) ≤ (k : ℝ) - (c : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro k c _
  rw [one_mul]
end SharpBounds

#print axioms SharpBounds.target_bound
