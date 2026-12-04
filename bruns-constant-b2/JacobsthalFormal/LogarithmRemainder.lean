import JacobsthalFormal.IntervalSoundness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option maxHeartbeats 4000000

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

def oddLogSum (w : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, w^(2*i+1)/(2*i+1)

/-- Exact cancellation of the even powers in the two degree-20 log polynomials. -/
theorem log_polynomial_difference (w : ℝ) :
    (∑ i ∈ Finset.range 20, w^(i+1)/(i+1)) -
    (∑ i ∈ Finset.range 20, (-w)^(i+1)/(i+1)) = 2*oddLogSum w 10 := by
  norm_num [oddLogSum, Finset.sum_range_succ]
  ring

theorem log_from_ratio {y : ℝ} (hy : 1 ≤ y) :
    Real.log (1+(y-1)/(y+1))-Real.log (1-(y-1)/(y+1)) = Real.log y := by
  have hy0 : 0 < y := by linarith
  have hd : y+1 ≠ 0 := by linarith
  have hm : 1-(y-1)/(y+1) ≠ 0 := by
    field_simp <;> linarith
  have hp : 1+(y-1)/(y+1) ≠ 0 := by
    field_simp <;> linarith
  rw [← Real.log_div hp hm]
  congr 1
  field_simp
  ring

end
end JacobsthalFormal
