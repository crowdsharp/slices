import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Rungs n vs. Ladder Spanning Trees τ(L_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({3, 6, 9} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((2 + Real.sqrt 3) ^ n - (2 - Real.sqrt 3) ^ n) / (2 * Real.sqrt 3)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem evalConjugate (z : ℝ) (hz : z^2 = 3) :
    (2 + z)^9 = 70226 + 40545*z := by
  have step (u v : ℝ) : (u+v*z)*(2+z) = (2*u+3*v)+(u+2*v)*z := by
    linear_combination v * hz
  have h0 : (2 + z)^0 = 1 + 0*z := by ring
  have h1 : (2 + z)^1 = 2 + 1*z := by
    rw [pow_succ, h0, step]
    ring
  have h2 : (2 + z)^2 = 7 + 4*z := by
    rw [pow_succ, h1, step]
    ring
  have h3 : (2 + z)^3 = 26 + 15*z := by
    rw [pow_succ, h2, step]
    ring
  have h4 : (2 + z)^4 = 97 + 56*z := by
    rw [pow_succ, h3, step]
    ring
  have h5 : (2 + z)^5 = 362 + 209*z := by
    rw [pow_succ, h4, step]
    ring
  have h6 : (2 + z)^6 = 1351 + 780*z := by
    rw [pow_succ, h5, step]
    ring
  have h7 : (2 + z)^7 = 5042 + 2911*z := by
    rw [pow_succ, h6, step]
    ring
  have h8 : (2 + z)^8 = 18817 + 10864*z := by
    rw [pow_succ, h7, step]
    ring
  have h9 : (2 + z)^9 = 70226 + 40545*z := by
    rw [pow_succ, h8, step]
    ring
  exact h9

private theorem count_le : (40545 : ℝ) ≤ ((2 + Real.sqrt 3)^9 -
    (2 - Real.sqrt 3)^9) / (2 * Real.sqrt 3) := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := evalConjugate _ h
  have hm := evalConjugate (-Real.sqrt 3) (by simpa only [neg_sq] using h)
  apply le_of_eq
  apply (eq_div_iff (by positivity)).2
  rw [sub_eq_add_neg (2 : ℝ) (Real.sqrt 3), hp, hm]
  ring

theorem target_point : pareto_pred (9) (40545) := by
  exact ⟨by norm_num, by norm_num, 9, by simp, by norm_num, count_le⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
