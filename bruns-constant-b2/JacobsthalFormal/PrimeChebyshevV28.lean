import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Primorial

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Chebyshev's theta function at a natural endpoint. -/
def primeThetaNat (n : ℕ) : ℝ :=
  ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)

end
end JacobsthalFormal
