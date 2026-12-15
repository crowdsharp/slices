import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-young-fenchel-deg2-idx11/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-young-fenchel-deg2-idx11` — Convex Duality & Inequalities · Degree-2 Fenchel Conjugates):
    Homogeneous Young–Fenchel Degree-2 Duality Constant (α = 2/3, Extremal Ratio r = 4/3).
    Exact homogeneous Fenchel–Young constant for degree m = 2 with primal stiffness α = 2/3 and coupling β = 16/9: sharp coefficient (m−1)α r^m = 32/27 attained along the ray x = (4/3) y. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y : ℝ,
    0 ≤ x → 0 ≤ y →
    ((16 : ℝ) / (9 : ℝ)) * x * (y ^ 1) ≤ ((2 : ℝ) / (3 : ℝ)) * (x ^ 2) + C * (y ^ 2)

theorem target_bound : target_pred (32/27) := by
  refine ⟨by norm_num, ?_⟩
  intro x y _ _
  simp only [pow_one]
  nlinarith only [sq_nonneg (x - (4/3 : ℝ)*y)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
