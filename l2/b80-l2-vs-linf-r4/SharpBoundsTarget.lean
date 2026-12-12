import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under l2/b80-l2-vs-linf-r4/ (exclude .lake/) -/


namespace SharpBounds

/-- Squared `ℓ₂` vs `ℓ_∞` distortion on `ℝ⁴`: `x₁^2 + x₂^2 + x₃^2 + x₄^2 ≤ C * (max ...)^2` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : ℝ,
    x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 ≤ C * (max (max |x₁| |x₂|) (max |x₃| |x₄|)) ^ 2

theorem target_bound : target_pred (4) := by
  intro x y z w
  let M := max (max |x| |y|) (max |z| |w|)
  have hx : |x| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hy : |y| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hz : |z| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hw : |w| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hs (a : ℝ) (h : |a| ≤ M) : a^2 ≤ M^2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  change x^2 + y^2 + z^2 + w^2 ≤ 4*M^2
  linarith only [hs x hx,hs y hy,hs z hz,hs w hw]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
