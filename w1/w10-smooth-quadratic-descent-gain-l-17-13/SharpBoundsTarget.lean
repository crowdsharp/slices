import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-smooth-quadratic-descent-gain-l-17-13/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-smooth-quadratic-descent-gain-l-17-13` — Optimization · Smooth Descent Conjugates):
    L-Smooth Quadratic Model Exact Dual Conjugate Constant 1/(2L) at L = 17/13.
    Exact Fenchel conjugate coefficient 1/(2L) = 13/34 of the L-smooth quadratic model ½L‖s‖₂² at L = 17/13, attained at the steepest-descent step s* = −(1/L)g. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (g s : Fin d → ℝ),
    -C * (∑ i : Fin d, (g i) ^ 2) ≤ (∑ i : Fin d, g i * s i) + ((17 : ℝ) / (26 : ℝ)) * (∑ i : Fin d, (s i) ^ 2)

theorem target_bound : target_pred (13/34) := by
  refine ⟨by norm_num, ?_⟩
  intro d g s
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg (17 * s i + 13 * g i)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
