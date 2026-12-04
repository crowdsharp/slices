import TwinJacobsthal.ContourSummation

open scoped BigOperators
open ArithmeticFunction

namespace TwinJacobsthal
noncomputable section

theorem T6_eq_sum (x : ℝ) :
    T6 x=∑ n∈(contourBelow x).filter (fun n => n.Coprime 6),(n.divisors.card:ℝ)/(n:ℝ) := by
  simp only [T6,contourSum,t6Arithmetic_apply,Finset.sum_filter]

end
end TwinJacobsthal
