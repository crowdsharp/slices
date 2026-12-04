import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Divisors
import TwinJacobsthal.ContourPrimeSupport
import Mathlib.Topology.Order.OrderClosed
import TwinJacobsthal.QMassFiniteChecker
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import TwinJacobsthal.ContourPolynomialCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Module
import Goldbach.J0ContourBridge
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Goldbach.J0AnalyticEnvelope
import TwinBrunSieve.FiveRoughSummatory

noncomputable section
namespace Goldbach.ArithmeticSupports
open scoped BigOperators

/-- The donor's rational sieve sum agrees with the retained regression
model, including the exact real floor and every squarefree/coprimality test. -/
theorem fiveRoughJ_eq_jFinite143 (W : ℝ) :
    TwinBrunSieve.fiveRoughJ W = PaperAudit.jFinite ⌊W⌋₊ := by
  rw [TwinBrunSieve.fiveRoughJ_explicit]
  rfl

/-- Equality of actual arithmetic sums; no asymptotic coefficient is assumed. -/
theorem J0Inclusive_eq_fiveRoughJ143 (W : ℝ) :
    J0Inclusive W = (TwinBrunSieve.fiveRoughJ W:ℝ) := by
  rw [fiveRoughJ_eq_jFinite143,J0Inclusive_eq_jFinite]

end Goldbach.ArithmeticSupports
