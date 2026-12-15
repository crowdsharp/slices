import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-friedrichs-robin-mesh-n20-kap-5-3/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-friedrichs-robin-mesh-n20-kap-5-3` — Numerical PDEs · Robin-Boundary Friedrichs Constants):
    Discrete Friedrichs–Robin Trace Constant on 20-Cell Mesh (Robin Stiffness κ₀ = 5/3).
    Exact discrete Robin-boundary trace constant 1/κ₀ + N = 103/5 on an 20-element mesh with boundary penalty κ₀ = 5/3, halving the Cauchy split 2(1/κ₀ + N) = 206/5. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ u : ℕ → ℝ,
    (u 20) ^ 2 ≤ C * (((5 : ℝ) / (3 : ℝ)) * (u 0) ^ 2 + (∑ j ∈ Finset.range 20, (u (j + 1) - u j) ^ 2))

theorem target_bound : target_pred (103/5) := by
  refine ⟨by norm_num, ?_⟩
  intro u
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 20)
    (fun _ : ℕ => (1 : ℝ)) (fun j => u (j + 1) - u j)
  simp only [one_mul, one_pow, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hc
  norm_num only [Nat.cast_ofNat] at hc
  nlinarith only [hc, sq_nonneg (u 20 - (103/3 : ℝ) * u 0)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
