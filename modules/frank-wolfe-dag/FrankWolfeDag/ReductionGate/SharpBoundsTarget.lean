import FrankWolfeDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace FrankWolfeDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro gap recurrence d m Cf atoms f g x s _ hCf hconvex hstep w k hw htotal hk
  let optimum := f (fun i => ∑ j : Fin m, w j * atoms j i)
  apply recurrence Cf (fun t => f (x t) - optimum) hCf _ k hk
  intro t
  let γ : ℝ := 2 / ((t : ℝ) + 2)
  change f (x (t + 1)) - optimum ≤ (1 - γ) * (f (x t) - optimum) + (γ^2 / 2) * Cf
  have hg := gap d m atoms f g (x t) (s t) w hconvex (hstep t).2.1 hw htotal
  change (∑ i, g (x t) i * (s t i - x t i)) ≤ optimum - f (x t) at hg
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hdesc := (hstep t).2.2.2
  change f (x (t + 1)) ≤ f (x t) + γ * (∑ i, g (x t) i * (s t i - x t i)) + (γ^2 / 2) * Cf at hdesc
  nlinarith only [hdesc, mul_le_mul_of_nonneg_left hg hγ]

#print axioms reduction_gate_ok
end FrankWolfeDag.ReductionGate
