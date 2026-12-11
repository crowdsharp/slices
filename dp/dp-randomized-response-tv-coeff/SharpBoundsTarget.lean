import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Pure ε-DP Total-Variation Slope tanh(ε/2) ≤ C · ε (`dp-randomized-response-tv-coeff`):
    Sharp linear total-variation ceiling tanh(ε/2) ≤ (1/2) ε for pure ε-differential privacy. -/
def DpRandomizedResponseTvCoeffBound (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → (Real.exp ε - 1) / (Real.exp ε + 1) ≤ C * ε

end SharpBounds

namespace SharpBounds
theorem target_bound : DpRandomizedResponseTvCoeffBound (1/2) := by
  intro e he
  let f : ℝ → ℝ := fun x => x/2-(Real.exp x-1)/(Real.exp x+1)
  have hd (x : ℝ) : HasDerivAt f
      (1/2-((Real.exp x)*(Real.exp x+1)-(Real.exp x-1)*Real.exp x)/(Real.exp x+1)^2) x := by
    exact ((hasDerivAt_id x).div_const 2).sub (((Real.hasDerivAt_exp x).sub_const 1).div
      ((Real.hasDerivAt_exp x).add_const 1) (by positivity))
  have mono : Monotone f := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) (by
    intro x
    rw [(hd x).deriv]
    have hx : 0<(Real.exp x+1)^2 := by positivity
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hx).2
    nlinarith only [sq_nonneg (Real.exp x-1)])
  have h := mono he
  change f 0 ≤ f e at h
  simp [f] at h
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
