import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Geometric tail exponential domination: `(1 - p)^k ≤ exp(-C * p * k)` for all `p ∈ [0, 1)` and `k : ℕ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (p : ℝ) (k : ℕ), 0 ≤ p → p < 1 →
    (1 - p) ^ k ≤ Real.exp (-C * p * (k : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  intro p k _ hp
  have h : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc
    _ ≤ Real.exp (-p)^k := pow_le_pow_left₀ (sub_nonneg.mpr hp.le) h _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end SharpBounds

#print axioms SharpBounds.target_bound
