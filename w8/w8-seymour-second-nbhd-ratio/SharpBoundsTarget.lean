import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Seymour Second-Neighborhood Proved Ratio (∃v, |N⁺⁺(v)| ≥ C |N⁺(v)|, Chen–Shen–Yuster C = 0.67815) (`w8-seymour-second-nbhd-ratio`):
    Chen–Shen–Yuster proved every oriented graph has a vertex with |N⁺⁺(v)| ≥ 0.67815 |N⁺(v)|; Seymour conjectures C = 1. -/
def target_pred (C : ℝ) : Prop := (67815 / 100000 : ℝ) ≤ C ∧ C ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (67815 / 100000 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
