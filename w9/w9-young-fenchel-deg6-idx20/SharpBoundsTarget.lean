import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-young-fenchel-deg6-idx20/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-young-fenchel-deg6-idx20` — Convex Duality & Inequalities · Degree-6 Fenchel Conjugates):
    Homogeneous Young–Fenchel Degree-6 Duality Constant (α = 3/4, Extremal Ratio r = 5/2).
    Exact homogeneous Fenchel–Young constant for degree m = 6 with primal stiffness α = 3/4 and coupling β = 28125/64: sharp coefficient (m−1)α r^m = 234375/256 attained along the ray x = (5/2) y. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y : ℝ,
    0 ≤ x → 0 ≤ y →
    ((28125 : ℝ) / (64 : ℝ)) * x * (y ^ 5) ≤ ((3 : ℝ) / (4 : ℝ)) * (x ^ 6) + C * (y ^ 6)

theorem target_bound : target_pred (234375/256) := by
  refine ⟨by norm_num, ?_⟩
  intro x y hx hy
  let z : ℝ := (5/2 : ℝ) * y
  have hz : 0 ≤ z := mul_nonneg (by norm_num) hy
  have h : 0 ≤ (3/4 : ℝ) * ((x-z)^2 *
      (x^4 + 2*x^3*z + 3*x^2*z^2 + 4*x*z^3 + 5*z^4)) :=
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by positivity))
  dsimp only [z] at h
  nlinarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
