import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PickPrimitiveTriangleAreaFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PickPrimitiveTriangleAreaFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pi/pick-primitive-triangle-area-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Minimum Area of a Non-Collinear Integer Lattice Triangle in ℤ² (Area(T) ≥ C = 1/2) (`pick-primitive-triangle-area-floor`):
    Exact minimum area C = 1/2 of any non-degenerate lattice triangle in Z^2. -/
def PickPrimitiveTriangleAreaFloorBound (C : ℝ) : Prop :=
  ∀ (x₀ y₀ x₁ y₁ x₂ y₂ : ℤ),
    (x₁ - x₀) * (y₂ - y₀) - (x₂ - x₀) * (y₁ - y₀) ≠ 0 →
    C ≤ ((1 / 2 : ℝ) * (((|(x₁ - x₀) * (y₂ - y₀) - (x₂ - x₀) * (y₁ - y₀)| : ℤ) : ℝ)))

theorem target_bound : PickPrimitiveTriangleAreaFloorBound (1/2) := by
  intro x0 y0 x1 y1 x2 y2 h
  let d := (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
  have hd : 0 < |d| := abs_pos.mpr h
  have hi : (1 : ℤ) ≤ |d| := by omega
  have hr : (1 : ℝ) ≤ ((|d| : ℤ) : ℝ) := by exact_mod_cast hi
  change (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ((|d| : ℤ) : ℝ)
  linarith only [hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
