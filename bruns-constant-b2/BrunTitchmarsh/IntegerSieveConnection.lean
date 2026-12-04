import BrunTitchmarsh.SparsePrimeComputations
import BrunTitchmarsh.FoldedEnumeration

namespace BrunTitchmarsh

theorem integerSieveTotals_eq (S W : ℕ) (ps : List ℕ) (phi psi : ℕ) :
    integerSieveTotals S W ps phi psi = foldedSieveTotals S W ps phi psi := by
  induction ps generalizing W phi psi with
  | nil => rfl
  | cons p ps ih =>
    simp only [integerSieveTotals, foldedSieveTotals, roundDown, roundUp]
    split_ifs <;> simp only [ih]

end BrunTitchmarsh
