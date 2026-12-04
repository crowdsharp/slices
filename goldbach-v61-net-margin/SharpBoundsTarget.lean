import Mathlib
import Goldbach.V61ExplicitEveningChecks

namespace SharpBounds

def GoldbachV61NetMarginBound (C actual : ℝ) : Prop :=
  C ≤ actual

end SharpBounds

namespace SharpBounds

/-- The outward-rounded lower sieve coefficient minus the three printed upper debits. -/
noncomputable def outwardNetMargin : ℝ :=
  0.9680321 - 0.7010117 - 0.2662667 - 0.0001726

theorem target_bound : GoldbachV61NetMarginBound 0.0005811 outwardNetMargin := by
  unfold GoldbachV61NetMarginBound outwardNetMargin
  exact Goldbach.ExplicitP2P3.evening_displayed_net_arithmetic
    le_rfl le_rfl le_rfl le_rfl

end SharpBounds

#print axioms SharpBounds.target_bound
