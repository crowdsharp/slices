import Mathlib
import V8ChebyshevSqrtPerron

namespace SharpBounds

def PiLi2QuarticCoeff (C : ℝ) (pi_fn li2_fn : ℝ → ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, Real.exp 4 ≤ x →
    |pi_fn x - li2_fn x| ≤ C * x / (Real.log x) ^ 4

end SharpBounds

namespace SharpBounds

open JacobsthalFormal JacobsthalFormal.V8Transfer

/-- The coefficient of the upstream quartic prime-counting bound. -/
noncomputable abbrev quarticCoefficient : ℝ := 67 * CSharp

theorem quarticCoefficient_upper :
    quarticCoefficient ≤ (79037354 / 10000000 : ℝ) * 10 ^ 56 := by
  unfold quarticCoefficient
  linarith only [CSharp_upper_precise]

theorem target_bound :
    PiLi2QuarticCoeff quarticCoefficient primeCountingReal offsetLogIntegral :=
  ⟨mul_pos (by norm_num) CSharp_pos,
    fun _ hx => primeCountingReal_sub_offsetLogIntegral_bound_67 hx⟩

end SharpBounds

#print axioms SharpBounds.target_bound
