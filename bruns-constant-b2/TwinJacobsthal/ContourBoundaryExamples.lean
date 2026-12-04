import TwinJacobsthal.ContourPrimeSupport
import TwinJacobsthal.ContourConvolution

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

theorem contourBelow_eq_empty {x : ℝ} (hx : x≤1) : contourBelow x=∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro n hn
  obtain ⟨hn,hlt⟩ := mem_contourBelow.mp hn
  have : (1:ℝ)≤n := by exact_mod_cast hn
  linarith

theorem contourSum_eq_zero_of_le_one (f : ArithmeticFunction ℝ) {x : ℝ} (hx : x≤1) :
    contourSum f x=0 := by simp [contourSum,contourBelow_eq_empty hx]

end
end TwinJacobsthal
