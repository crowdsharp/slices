import MagicSquareSquaresDag.Specs
import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Prod

namespace MagicSquareSquaresDag.SevenOfEightLinesDistinctSquaresWitness


theorem seven_lines_bremner_sq_ok : MagicSquareSquaresDag.Specs.SevenOfEightLinesDistinctSquaresWitnessSpec := by
  let x : Fin 3 → Fin 3 → ℕ := ![![58, 46, 127], ![94, 113, 2], ![97, 82, 74]]
  have hinj : ∀ p q : Fin 3 × Fin 3, x p.1 p.2 = x q.1 q.2 → p = q := by decide
  exact ⟨x, 21609, by decide, hinj, by decide, by decide, by decide⟩

end MagicSquareSquaresDag.SevenOfEightLinesDistinctSquaresWitness
