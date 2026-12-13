import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Minimum Positive Area of Any Lattice Triangle in ℤ² (Exact C = 1/2) (`w8-pick-primitive-triangle-area`):
    Every non-degenerate triangle with vertices in ℤ² has area a positive half-integer ≥ 1/2. -/
def target_pred (C : ℝ) : Prop := (1 / 2 : ℝ) ≤ C ∧ C ≤ 1 / 2

end SharpBounds

namespace SharpBounds

def latticeDet (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

theorem latticeTriangleHalfArea (p q r : ℤ × ℤ) (h : latticeDet p q r ≠ 0) :
    (1/2 : ℝ) ≤ |(latticeDet p q r : ℝ)| / 2 := by
  have hs : (1:ℤ) ≤ |latticeDet p q r| := by
    have hp := abs_pos.mpr h
    omega
  have hs' : (1:ℝ) ≤ |(latticeDet p q r : ℝ)| := by exact_mod_cast hs
  linarith

theorem unitTriangleExact :
    (|(latticeDet (0,0) (1,0) (0,1) : ℝ)| / 2) = 1/2 := by
  norm_num [latticeDet]

theorem target_bound : target_pred (1 / 2 : ℝ) :=
  ⟨le_rfl,le_rfl⟩

end SharpBounds

#print axioms SharpBounds.target_bound
