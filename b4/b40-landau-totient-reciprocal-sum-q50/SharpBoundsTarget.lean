import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Reciprocal Totient Prefix ∑_{q=1}^{50} 1/φ(q) ≤ C (Landau's Bombieri–Vinogradov Weight) (`sum_{q=1..50} 1 / phi(q) <= C  (8 -> sharp 276079/36432 = 7.577925999...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 50).sum (fun q => (1 : ℝ) / (Nat.totient q : ℝ)))) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (276079/36432) := by
  have he : (Finset.Icc 1 50).sum (fun q => (1:ℚ)/(q.totient:ℚ)) = (276079/36432:ℚ) := by decide +kernel
  have hr := congrArg (fun z : ℚ => (z:ℝ)) he
  push_cast at hr
  exact hr.le
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
