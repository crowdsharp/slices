import Subcubic.Wheel210WeightedDeletion
import Subcubic.FullSquareDeletion

/-! The new quotient budget in the existing squarefree P2 criterion.
The numerical positivity premise remains an obligation for each window. -/
namespace Subcubic.Wheel210
open Oppermann
open scoped BigOperators

theorem quotient_budget_234_implies_odd_squarefree_P2 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U k₂ ρ z : ℝ}
    (hX : 1 < X) (hXU : X < U) (hk₂ : 0 < k₂) (hz : 100000 ≤ z)
    (hlam : 0 ≤ 3-k₂*ρ) (hratio : Real.log U/Real.log X ≤ ρ)
    (hlower : 15^2*X^(1/k₂) ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < z^5)
    (hpositive : 0 < (3-k₂*ρ)*(siftedSet (oddRealInterval X U) z).card -
      analyticPrimeDeletionBound (117/50) (U-X) z (X^(1/k₂)) -
      (3-k₂*ρ)*(∑ p ∈ primeSquareWindow z U,
        ((divisibleSet (oddRealInterval X U) (p^2)).card : ℝ))) :
    ∃ a ∈ oddRealInterval X U, OddSquarefreeAlmostPrime 2 a := by
  have hdel := weighted_prime_deletion_234 hgreaves hprime (by linarith : 0 ≤ X) hXU hz
    (Real.one_lt_rpow hX (one_div_pos.mpr hk₂)) hlower hupper
  apply endpoint_sieve_expression_implies_odd_squarefree_P2
    (X := X) (U := U) (k₂ := k₂) (ρ := ρ) (z := z)
  · intro a ha
    have hl := (mem_oddRealInterval.mp ha).1
    exact_mod_cast (show (0 : ℝ) < a by linarith only [hX, hl])
  · exact fun a ha => (mem_oddRealInterval.mp ha).2.1.le
  · exact hX
  · exact hk₂
  · linarith
  · exact hlam
  · exact hratio
  · exact hpositive.trans_le (sub_le_sub_right (sub_le_sub_left hdel _) _)

theorem quotient_budget_249_implies_odd_squarefree_P2 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U k₂ ρ z : ℝ}
    (hX : 1 < X) (hXU : X < U) (hk₂ : 0 < k₂) (hz : 100000 ≤ z)
    (hlam : 0 ≤ 3-k₂*ρ) (hratio : Real.log U/Real.log X ≤ ρ)
    (hlower : 121^2*X^(1/k₂) ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < z^5)
    (hpositive : 0 < (3-k₂*ρ)*(siftedSet (oddRealInterval X U) z).card -
      analyticPrimeDeletionBound (249/100) (U-X) z (X^(1/k₂)) -
      (3-k₂*ρ)*(∑ p ∈ primeSquareWindow z U,
        ((divisibleSet (oddRealInterval X U) (p^2)).card : ℝ))) :
    ∃ a ∈ oddRealInterval X U, OddSquarefreeAlmostPrime 2 a := by
  have hdel := weighted_prime_deletion_249 hgreaves hprime (by linarith : 0 ≤ X) hXU hz
    (Real.one_lt_rpow hX (one_div_pos.mpr hk₂)) hlower hupper
  apply endpoint_sieve_expression_implies_odd_squarefree_P2
    (X := X) (U := U) (k₂ := k₂) (ρ := ρ) (z := z)
  · intro a ha
    have hl := (mem_oddRealInterval.mp ha).1
    exact_mod_cast (show (0 : ℝ) < a by linarith only [hX, hl])
  · exact fun a ha => (mem_oddRealInterval.mp ha).2.1.le
  · exact hX
  · exact hk₂
  · linarith
  · exact hlam
  · exact hratio
  · exact hpositive.trans_le (sub_le_sub_right (sub_le_sub_left hdel _) _)

end Subcubic.Wheel210
