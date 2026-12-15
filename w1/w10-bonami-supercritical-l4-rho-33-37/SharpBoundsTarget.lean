import Mathlib.Basic.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-bonami-supercritical-l4-rho-33-37` — Discrete Harmonic Analysis · Supercritical Hypercontractivity):
    Bonami–Beckner Supercritical Two-Point L²→L⁴ Noise Ratio at ρ = 33/37.
    Exact boolean two-point fourth-moment inflation factor 8ρ⁴/(6ρ²−1−ρ⁴) = 2371842/1471241 at correlation ρ = 33/37 > 1/√3, interpolating between Bonami's threshold 1 and Clarkson's ρ=1 constant 2. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ,
    ((a + ((33 : ℝ) / (37 : ℝ)) * b) ^ 4 + (a - ((33 : ℝ) / (37 : ℝ)) * b) ^ 4) / 2 ≤ C * (a ^ 2 + b ^ 2) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2371842/1471241 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro a b
  nlinarith only [sq_nonneg ((1898/1369 : ℝ) * a^2 - (3286602/1874161 : ℝ) * b^2)]

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (2371842/1471241 : ℝ) ≤ C := by
  let a := Real.sqrt (3286602/1874161 : ℝ)
  let b := Real.sqrt (1898/1369 : ℝ)
  have ha : a^2 = (3286602/1874161 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb : b^2 = (1898/1369 : ℝ) := Real.sq_sqrt (by norm_num)
  have hexpansion :
      ((a+(33/37 : ℝ)*b)^4+(a-(33/37 : ℝ)*b)^4)/2 =
        (a^2)^2 + (6534/1369 : ℝ)*a^2*b^2 + (1185921/1874161 : ℝ)*(b^2)^2 := by ring
  have hw := hc.2 a b
  rw [hexpansion, ha, hb] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
