import Subcubic.EulerTailProducts
import Oppermann.Window1Constants

/-! Pure rational Taylor certificates for the two exponential tail factors. -/
namespace Subcubic

theorem exp_one_over_3721_upper :
    Real.exp (1/3721) < (10002687811/10000000000:ℝ) := by
  have h : (0:ℝ) < Real.exp (1/3721) ∧
      Real.exp (1/3721) < (10002687811/10000000000:ℝ) := by
    apply Oppermann.exp_bounds_from_series 8
    all_goals norm_num [abs_div, Finset.sum_range_succ, Nat.factorial]
  exact h.2

theorem exp_two_over_61_upper :
    Real.exp (2/61) < (10333302979/10000000000:ℝ) := by
  have h : (0:ℝ) < Real.exp (2/61) ∧
      Real.exp (2/61) < (10333302979/10000000000:ℝ) := by
    apply Oppermann.exp_bounds_from_series 8
    all_goals norm_num [abs_div, Finset.sum_range_succ, Nat.factorial]
  exact h.2

theorem eulerPrimeOne_tail_rational_upper :
    (∏' p : EulerTailPrime, (1+eulerPrimeOneTerm p.val)) <
      (10002687811/10000000000:ℝ) :=
  eulerPrimeOne_infinite_tail.2.trans exp_one_over_3721_upper

theorem eulerPrimeSqrt_tail_rational_upper :
    (∏' p : EulerTailPrime, (1+eulerPrimeSqrtTerm p.val)) <
      (10333302979/10000000000:ℝ) :=
  eulerPrimeSqrt_infinite_tail.2.trans exp_two_over_61_upper

end Subcubic
