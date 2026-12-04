import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-! Historical Pass01 obstructions. Revision 3 repairs the old decimal J0
envelope and weakens the sub-half squarefree claim. The counterexamples below
remain true for the old formulas; they do not refute those repairs. -/
noncomputable section
namespace Goldbach
namespace PaperAudit

open scoped BigOperators

/-- The exact unrestricted J0 at an integer cutoff, evaluated in rational arithmetic. -/
def jFinite (N : ℕ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 N, if Squarefree d ∧ d.Coprime 6 then
    ∏ p ∈ d.primeFactors, (2 : ℚ) / ((p : ℚ) - 2) else 0

end PaperAudit
end Goldbach
