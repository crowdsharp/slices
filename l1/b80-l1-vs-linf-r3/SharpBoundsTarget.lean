import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under l1/b80-l1-vs-linf-r3/ (exclude .lake/) -/


namespace SharpBounds

/-- Sharp `ℓ₁` vs `ℓ_∞` distortion on `ℝ³`: `|x₁| + |x₂| + |x₃| ≤ C * max |x₁| (max |x₂| |x₃|)` (`C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x₁ x₂ x₃ : ℝ, |x₁| + |x₂| + |x₃| ≤ C * max |x₁| (max |x₂| |x₃|)

theorem target_bound : target_pred (3) := by
  intro x y z
  have hx := le_max_left |x| (max |y| |z|)
  have hy := (le_max_left |y| |z|).trans (le_max_right |x| (max |y| |z|))
  have hz := (le_max_right |y| |z|).trans (le_max_right |x| (max |y| |z|))
  linarith only [hx,hy,hz]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
