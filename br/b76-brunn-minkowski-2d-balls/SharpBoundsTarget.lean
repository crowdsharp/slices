/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under br/b76-brunn-minkowski-2d-balls/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring

private theorem disk_sum_root (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.sqrt (Real.pi * (r+s)^2) = Real.sqrt (Real.pi*r^2) + Real.sqrt (Real.pi*s^2) := by
  simp only [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hr, Real.sqrt_sq hs,
    Real.sqrt_sq (add_nonneg hr hs),mul_add]


namespace SharpBounds

/-- Brunn–Minkowski inequality on homothetic 2D disks: `C * (√(π*r₁^2) + √(π*r₂^2)) ≤ √(π*(r₁+r₂)^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
    C * (Real.sqrt (Real.pi * r₁ ^ 2) + Real.sqrt (Real.pi * r₂ ^ 2))
      ≤ Real.sqrt (Real.pi * (r₁ + r₂) ^ 2)

theorem target_bound : target_pred (1 : ℝ) := by
  intro r s hr hs
  rw [one_mul, disk_sum_root r s hr.le hs.le]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
