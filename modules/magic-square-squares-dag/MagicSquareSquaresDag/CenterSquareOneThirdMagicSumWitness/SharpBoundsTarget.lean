import MagicSquareSquaresDag.Specs
import Mathlib.Algebra.BigOperators.Fin

namespace MagicSquareSquaresDag.CenterSquareOneThirdMagicSumWitness

theorem center_one_third_magic_sq_ok : Specs.CenterSquareOneThirdMagicSumWitnessSpec := by
  intro x S rows cols diagonal anti
  have r₀ := rows 0
  have r₁ := rows 1
  have r₂ := rows 2
  have c₁ := cols 1
  simp only [Fin.sum_univ_three] at r₀ r₁ r₂ c₁
  omega

#print axioms center_one_third_magic_sq_ok
end MagicSquareSquaresDag.CenterSquareOneThirdMagicSumWitness
