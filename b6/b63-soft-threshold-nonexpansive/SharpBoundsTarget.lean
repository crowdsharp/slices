import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/so/b63-soft-threshold-nonexpansive/ (exclude .lake/) -/


namespace SharpBounds

/-- Soft-thresholding (L¹ proximal operator) 1-Lipschitz bound (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y lam : ℝ, 0 ≤ lam →
    let S := fun t : ℝ => if lam < t then t - lam else if t < -lam then t + lam else 0
    |S x - S y| ≤ C * |x - y|

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one,?_⟩
  intro x y lam hl
  dsimp only
  rw [one_mul,abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (x-y),
    neg_le_abs (x-y), abs_nonneg (x-y)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
