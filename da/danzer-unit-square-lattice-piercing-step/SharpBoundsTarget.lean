import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.DanzerUnitSquareLatticePiercingStepBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : DanzerUnitSquareLatticePiercingStepBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/da/danzer-unit-square-lattice-piercing-step/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Maximum Square-Lattice Step Size Piercing All Axis-Aligned Unit Squares (h ≤ C = 1) (`danzer-unit-square-lattice-piercing-step`):
    Exact maximum grid step C = 1 for which (C*Z)^2 pierces every translated unit square. -/
def DanzerUnitSquareLatticePiercingStepBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ x₀ y₀ : ℝ, ∃ m n : ℤ,
    x₀ ≤ C * (m : ℝ) ∧ C * (m : ℝ) ≤ x₀ + 1 ∧
    y₀ ≤ C * (n : ℝ) ∧ C * (n : ℝ) ≤ y₀ + 1

theorem target_bound : DanzerUnitSquareLatticePiercingStepBound (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro x y
  simp only [one_mul]
  exact ⟨⌈x⌉, ⌈y⌉, Int.le_ceil x, (Int.ceil_lt_add_one x).le, Int.le_ceil y, (Int.ceil_lt_add_one y).le⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
