import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Minimal Absolute Cubic Discriminant |Δ| = 23 ≤ C of Smyth's Non-Reciprocal Extremal Polynomial x³ − x − 1 (`min{|a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c| > 0 : Irreducible(x^3+a*x^2+b*x+c)} <= C  (31 -> 23)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b c : ℤ, (∀ x ∈ Finset.Icc (-3 : ℤ) 3, x ^ 3 + a * x ^ 2 + b * x + c ≠ 0) ∧ (let disc : ℤ := a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c; disc ≠ 0 ∧ (disc.natAbs : ℝ) ≤ C)

end SharpBounds

namespace SharpBounds
private theorem smyth_no_int_root (x : ℤ) : x^3 - x - 1 ≠ 0 := by
  intro he
  have h : x ∣ (1:ℤ) := ⟨x^2-1,by linarith only [he]⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h) with h | h <;> subst x <;> norm_num at he

open Polynomial in
theorem smyth_irreducible : Irreducible ((X:ℤ[X])^3-(X+1)) := by
  have hm : ((X:ℤ[X])^3-(X+1)).Monic := monic_X_pow_sub (by compute_degree!)
  have hd : ((X:ℤ[X])^3-(X+1)).natDegree = 3 := by compute_degree!
  apply (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2
  apply (roots_eq_zero_iff_not_isRoot hm.ne_zero).2
  intro x hx
  change eval x (X^3-(X+1)) = 0 at hx
  simp at hx
  exact smyth_no_int_root x (by linarith)

theorem target_bound : target_pred (23) := by
  refine ⟨0,-1,-1,?_,?_⟩
  · intro x _ he
    apply smyth_no_int_root x
    linarith only [he]
  · norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
