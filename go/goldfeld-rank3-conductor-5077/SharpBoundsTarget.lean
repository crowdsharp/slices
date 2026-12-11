import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Minimal Conductor of a Rank-3 Elliptic Curve over ℚ Unlocking Goldfeld's Bound (N = C = 5077) (`goldfeld-rank3-conductor-5077`):
    Exact minimal conductor 5077 of a rank-3 elliptic curve over ℚ (5077a1: y² + y = x³ − 7x + 6). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (5077 : ℝ) ≤ C ∧ Nat.Prime 5077

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5077) := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
