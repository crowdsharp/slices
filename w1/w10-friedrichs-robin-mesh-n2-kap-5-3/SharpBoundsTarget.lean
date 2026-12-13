import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-friedrichs-robin-mesh-n2-kap-5-3/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-friedrichs-robin-mesh-n2-kap-5-3` — Numerical PDEs · Robin-Boundary Friedrichs Constants):
    Discrete Friedrichs–Robin Trace Constant on 2-Cell Mesh (Robin Stiffness κ₀ = 5/3).
    Exact discrete Robin-boundary trace constant 1/κ₀ + N = 13/5 on an 2-element mesh with boundary penalty κ₀ = 5/3, halving the Cauchy split 2(1/κ₀ + N) = 26/5. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ u : ℕ → ℝ,
    (u 2) ^ 2 ≤ C * (((5 : ℝ) / (3 : ℝ)) * (u 0) ^ 2 + (∑ j ∈ Finset.range 2, (u (j + 1) - u j) ^ 2))

theorem target_bound : target_pred (13/5) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro u
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  nlinarith only [
    sq_nonneg (u 0 - (3/13) * u 2),
    sq_nonneg (u 1 - u 0 - (5/13) * u 2),
    sq_nonneg (u 2 - u 1 - (5/13) * u 2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
