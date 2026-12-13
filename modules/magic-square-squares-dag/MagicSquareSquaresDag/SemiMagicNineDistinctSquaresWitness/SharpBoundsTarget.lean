import MagicSquareSquaresDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod

namespace MagicSquareSquaresDag.SemiMagicNineDistinctSquaresWitness

-- Lee Sallows's semimagic square, recorded in OEIS A267118.
private def roots : Fin 3 → Fin 3 → ℕ :=
  ![![127, 46, 58], ![2, 113, 94], ![74, 82, 97]]

theorem semi_magic_9squares_ok : Specs.SemiMagicNineDistinctSquaresWitnessSpec := by
  refine ⟨roots, 21609, ?_, ?_, ?_, ?_⟩
  · decide
  · change ∀ a b : Fin 3 × Fin 3, roots a.1 a.2 = roots b.1 b.2 → a = b
    decide
  · decide
  · decide

#print axioms semi_magic_9squares_ok
end MagicSquareSquaresDag.SemiMagicNineDistinctSquaresWitness
