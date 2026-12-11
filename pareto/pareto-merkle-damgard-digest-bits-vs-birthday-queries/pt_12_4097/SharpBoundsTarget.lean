import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Hash Digest Bit-Length b vs. Guaranteed Pigeonhole Collision Threshold 2ᵇ + 1 (`pareto-merkle-damgard-digest-bits-vs-birthday-queries`):
    2D hash digest width b vs. deterministic pigeonhole collision query threshold 2^b + 1 (4 ≤ b ≤ 12). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 17 ≤ y ∧
  ∃ b : ℕ, 4 ≤ b ∧ b ≤ 12 ∧
    (b : ℝ) ≤ x ∧
    y ≤ ((2 ^ b + 1 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (12) (4097) := by
  refine ⟨by norm_num,by norm_num,12,?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
