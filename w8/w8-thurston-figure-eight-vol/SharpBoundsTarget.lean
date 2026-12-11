import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Figure-Eight Knot Complement Hyperbolic Volume (2 V_tet = 2.0298832128...) (`w8-thurston-figure-eight-vol`):
    By Cao–Meyerhoff (2001), the figure-eight knot complement and its sister achieve the minimum volume 2.0298832128... among all orientable cusped hyperbolic 3-manifolds. -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 2029884 / 1000000

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2029883 / 1000000) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
