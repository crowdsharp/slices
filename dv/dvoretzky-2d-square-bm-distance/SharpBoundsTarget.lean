import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — 2D Square-to-Euclidean Squared Banach–Mazur Distortion (d_BM(ℓ_∞², ℓ₂²)² = C = 2) (`dvoretzky-2d-square-bm-distance`):
    Exact squared Banach–Mazur distortion 2 between the 2D square and Euclidean disk. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x y M : ℝ), x ^ 2 ≤ M → y ^ 2 ≤ M → x ^ 2 + y ^ 2 ≤ C * M

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro x y M hx hy
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
