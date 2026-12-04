import BrunTitchmarsh.PrimeTailCellsEval47

namespace TwinBrunSieve.Certificate74
open BrunTitchmarsh JacobsthalFormal JacobsthalLean
/-- Use the certified fixed-point logarithm at each of the three arguments.
A failed logarithm cannot pass the donor's validity check. -/
def refinedCell (a b cap : ℕ) : TailCell47 :=
  ⟨a,b,(wideLogPosNat47 a).getD ⟨0,0⟩,(wideLogPosNat47 b).getD ⟨0,0⟩,
    (wideLogPosNat47 (a-3001999)).getD ⟨0,0⟩,cap⟩
end TwinBrunSieve.Certificate74
