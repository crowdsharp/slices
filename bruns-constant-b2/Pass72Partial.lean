import Pass72Moments
import TwinBrunSieve.RationalPrimeSums

namespace TwinBrunSieve.Certificate72
open scoped BigOperators

theorem slope_partial (n : Nat) : manuscriptS1Partial n =
    2*Real.log 2+Real.log 3+slopeSum (fun p => Real.log p) n := by
  simp only [manuscriptS1Partial,primeCutoff_sum_eq_filter,Finset.sum_filter,slopeSum,head]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> by_cases h5 : 5 ≤ p <;> simp [hp,h5,largePrimeSlopeTerm,slope]

theorem curve_partial (n : Nat) : manuscriptS2Partial n =
    -4*(Real.log 2)^2-(3/2)*(Real.log 3)^2-curveSum (fun p => Real.log p) n := by
  simp only [manuscriptS2Partial,primeCutoff_sum_eq_filter,Finset.sum_filter,curveSum,head,sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> by_cases h5 : 5 ≤ p <;> simp [hp,h5,largePrimeCurvatureTerm,curvature,neg_div]

end TwinBrunSieve.Certificate72


