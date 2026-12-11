import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Hedge / Multiplicative Weights Squared Minimax Regret Constant (`hedge-regret-squared-coeff`):
    Sharp constant C = 1/2 in the squared Hedge / Exponentially-Weighted Forecaster regret bound. -/
def HedgeRegretSquaredCoeffBound (C : ℝ) : Prop :=
  ∀ (N T : ℕ) (R : ℝ),
    2 ≤ N → 1 ≤ T → 0 ≤ R →
    (∀ η : ℝ, 0 < η → R ≤ (Real.log (N : ℝ)) / η + (η * (T : ℝ)) / 8) →
    R ^ 2 ≤ C * (T : ℝ) * Real.log (N : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : HedgeRegretSquaredCoeffBound (1/2) := by
  intro N T R hN hT hR bound
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have ht : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  let η := Real.sqrt (8*Real.log (N:ℝ)/T)
  have he : 0<η := Real.sqrt_pos.mpr (by positivity)
  have heq : η^2 = 8*Real.log (N:ℝ)/T := Real.sq_sqrt (by positivity)
  have pot := bound η he
  have hid := (eq_div_iff ht.ne').mp heq
  have hmul := mul_le_mul_of_nonneg_right pot he.le
  rw [add_mul,div_mul_cancel₀ _ he.ne'] at hmul
  have hopt : R ≤ η*T/4 := by apply (le_of_mul_le_mul_right · he); nlinarith only [hmul,hid] 
  have hsq := pow_le_pow_left₀ hR hopt 2
  have hj := congrArg (fun z : ℝ => z*T) hid
  nlinarith only [hsq,hj]
end SharpBounds

#print axioms SharpBounds.target_bound
