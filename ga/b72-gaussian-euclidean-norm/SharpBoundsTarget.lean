import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ga/b72-gaussian-euclidean-norm/ (exclude .lake/) -/


namespace SharpBounds

/-- Gaussian integer Euclidean covering radius squared: `∀ x y : ℝ, ∃ a b : ℤ, (x - a)^2 + (y - b)^2 ≤ C` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℝ, ∃ a b : ℤ, (x - (a : ℝ)) ^ 2 + (y - (b : ℝ)) ^ 2 ≤ C

theorem target_bound : target_pred (1/2) := by
  intro x y
  refine ⟨round x, round y, ?_⟩
  have h (z : ℝ) : (z - (round z : ℝ))^2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs (z - (round z : ℝ))]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (abs_sub_round z)
  linarith [h x, h y]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
