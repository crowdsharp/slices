import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.List.Range

namespace BrunTitchmarsh

def coprimePrimeSegment (P a len : ℕ) : List ℕ :=
  (List.range' a len).filter (fun n => decide (n.Coprime P))

end BrunTitchmarsh
