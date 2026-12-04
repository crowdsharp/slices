import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Divisors
import Goldbach.Counterexamples
import Mathlib.Tactic.IntervalCases
import TwinJacobsthal.ContourPrimeSupport

/-! The inclusive J0 sum, its exact arithmetic meaning, and comparison with
finite prime supports. Endpoint transfer to the companion G2 follows separately. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def J0Inclusive (W : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊W⌋₊, TwinJacobsthal.gContourArithmetic n

/-- Exact agreement with the rational regression definition at every real level. -/
theorem J0Inclusive_eq_jFinite (W : ℝ) :
    J0Inclusive W = (PaperAudit.jFinite ⌊W⌋₊ : ℝ) := by
  unfold J0Inclusive PaperAudit.jFinite
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  rw [TwinJacobsthal.gContourArithmetic_apply]
  by_cases hc : n.Coprime 6 ∧ Squarefree n
  · rw [if_pos hc, if_pos ⟨hc.2, hc.1⟩]
    push_cast
    rfl
  · rw [if_neg hc, if_neg (fun h => hc ⟨h.2, h.1⟩)]
    norm_num

end ArithmeticSupports
end Goldbach
