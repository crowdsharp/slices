import MertensFunctionDag.Specs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace MertensFunctionDag.MobiusDivisorCancellationWitness


theorem mobius_divisor_cancel_ok : MertensFunctionDag.Specs.MobiusDivisorCancellationWitnessSpec := by

  intro m hm
  have hSumZ : ∑ d ∈ Nat.divisors m, ArithmeticFunction.moebius d = (0 : ℤ) := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
    simp [show m ≠ 1 by omega]
  rw [Finset.sum_filter]
  calc
    _ = ((∑ d ∈ Nat.divisors m, ArithmeticFunction.moebius d : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : Squarefree d
      · have hDistinct := (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
          hd.ne_zero).mpr hd
        rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hDistinct
        rw [ite_eq_left hd, ArithmeticFunction.moebius_apply_of_squarefree hd, ← hDistinct,
          Int.cast_pow, Int.cast_neg, Int.cast_one]
      · rw [ite_eq_right hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd, Int.cast_zero]
    _ = 0 := by rw [hSumZ,Int.cast_zero]


end MertensFunctionDag.MobiusDivisorCancellationWitness
