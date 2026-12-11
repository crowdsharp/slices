import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — 2D Box Brunn–Minkowski Sharp Constant (√(ab) + √(cd) ≤ C √((a+c)(b+d)), C = 1) (`w7-brunn-minkowski-2d-const`):
    Exact C = 1 base step for 2D axis-aligned rectangles. -/
def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) ≤ C ∧ ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    Real.sqrt (a * b) + Real.sqrt (c * d) ≤ C * Real.sqrt ((a + c) * (b + d))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨le_rfl, ?_⟩
  intro a b c d ha hb hc hd
  rw [one_mul]
  apply Real.le_sqrt_of_sq_le
  have h1 := Real.sq_sqrt (mul_nonneg ha hb)
  have h2 := Real.sq_sqrt (mul_nonneg hc hd)
  have hs : (Real.sqrt (a*b)*Real.sqrt (c*d))^2 = (a*b)*(c*d) := by rw [mul_pow,h1,h2]
  have h : 2*(Real.sqrt (a*b)*Real.sqrt (c*d)) ≤ a*d+b*c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hs]
    nlinarith only [sq_nonneg (a*d-b*c)]
  nlinarith only [h1,h2,h]
end SharpBounds

#print axioms SharpBounds.target_bound
