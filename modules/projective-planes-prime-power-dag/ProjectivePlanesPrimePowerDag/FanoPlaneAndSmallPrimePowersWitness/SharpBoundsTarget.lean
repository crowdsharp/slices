import ProjectivePlanesPrimePowerDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace ProjectivePlanesPrimePowerDag.FanoPlaneAndSmallPrimePowersWitness

private def fanoEntry (i j : Fin 7) : ℕ :=
  if (j.val + 7 - i.val) % 7 = 0 ∨ (j.val + 7 - i.val) % 7 = 1 ∨
      (j.val + 7 - i.val) % 7 = 3 then 1 else 0

private theorem fanoBinary (i j : Fin 7) : fanoEntry i j = 0 ∨ fanoEntry i j = 1 := by
  unfold fanoEntry
  split <;> simp

private theorem fanoRow (i : Fin 7) : ∑ j : Fin 7, fanoEntry i j = 3 := by
  fin_cases i <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] <;> decide

private theorem fanoIntersection (i k : Fin 7) (h : i ≠ k) :
    ∑ j : Fin 7, fanoEntry i j * fanoEntry k j = 1 := by
  fin_cases i <;> fin_cases k <;>
    first | exact (h rfl).elim | (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; decide)
theorem fano_and_small_prime_powers_ok : ProjectivePlanesPrimePowerDag.Specs.FanoPlaneAndSmallPrimePowersWitnessSpec := by
  constructor
  · exact ⟨fanoEntry, fanoBinary, fanoRow, fanoIntersection⟩
  · intro q hq hq' h6
    interval_cases q
    · exact (Nat.prime_two).isPrimePow
    · exact (Nat.prime_three).isPrimePow
    · exact (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, rfl⟩
    · exact (show Nat.Prime 5 by decide).isPrimePow
    · exact (h6 rfl).elim
    · exact (show Nat.Prime 7 by decide).isPrimePow
    · exact (isPrimePow_nat_iff 8).mpr ⟨2, 3, Nat.prime_two, by decide, rfl⟩
    · exact (isPrimePow_nat_iff 9).mpr ⟨3, 2, Nat.prime_three, by decide, rfl⟩

end ProjectivePlanesPrimePowerDag.FanoPlaneAndSmallPrimePowersWitness
