import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Random 10-SAT First-Moment Density Upper Bound 2^{10} ln 2 ≤ C (≈ 709.78) (First-moment unsatisfiability clause-to-variable density bound for random 10-SAT). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((2 : ℝ) ^ 10) * Real.log 2 ≤ C

theorem target_bound : target_pred (709790/1000) := by
  norm_num [target_pred]
  linarith only [Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
