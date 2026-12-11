import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Crouzeix–Palencia Universal Numerical-Range Functional Calculus Constant (C ≤ 1 + √2) (`crouzeix-palencia-universal-upper-constant`):
    Certified dimension-free upper constant in Crouzeix's numerical-range functional calculus inequality. -/
def target_prop (C : ℝ) : Prop :=
  1 + Real.sqrt 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (241421356237309505 / 100000000000000000) := by
  have hs : Real.sqrt 2 ≤ (141421356237309505 : ℝ) / 100000000000000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold target_prop
  calc
    _ ≤ 1 + (141421356237309505 : ℝ) / 100000000000000000 := add_le_add le_rfl hs
    _ = _ := by norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
