import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Nash–Kuiper C¹ Isometric Embedding Codimension Offset (N = n + C, C = 1 Kuiper / 2 Nash) (`w8-nash-kuiper-c1-codim`):
    Kuiper (1955) sharpened Nash's n + 2 C¹ isometric embedding codimension down to n + 1. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
