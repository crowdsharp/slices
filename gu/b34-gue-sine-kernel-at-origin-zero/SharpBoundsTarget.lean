import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace SharpBounds

/-- Montgomery–Dyson GUE Pair-Correlation Density 1 − (sin(πu)/(πu))² Limit as Normalized Spacing u → 0⁺ (`lim_{u -> 0, u != 0} (1 - (sin(pi * u) / (pi * u))^2) = C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ → |(1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2) - C| ≤ ε

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0) := by
  intro ε he
  have hc : Continuous (fun u : ℝ => 1 - (Real.sinc (Real.pi*u))^2) :=
    continuous_const.sub ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) ε he
  refine ⟨δ,hδ,fun u hu hu' => ?_⟩
  have near : dist u 0 < δ := by simpa [Real.dist_eq, abs_of_pos hu] using hu'
  simpa [Real.dist_eq, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu.ne')] using (h near).le
end SharpBounds

#print axioms SharpBounds.target_bound
