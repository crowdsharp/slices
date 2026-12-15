import Mathlib.Basic.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-bonami-supercritical-l4-rho-16-19` — Discrete Harmonic Analysis · Supercritical Hypercontractivity):
    Bonami–Beckner Supercritical Two-Point L²→L⁴ Noise Ratio at ρ = 16/19.
    Exact boolean two-point fourth-moment inflation factor 8ρ⁴/(6ρ²−1−ρ⁴) = 524288/358639 at correlation ρ = 16/19 > 1/√3, interpolating between Bonami's threshold 1 and Clarkson's ρ=1 constant 2. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ,
    ((a + ((16 : ℝ) / (19 : ℝ)) * b) ^ 4 + (a - ((16 : ℝ) / (19 : ℝ)) * b) ^ 4) / 2 ≤ C * (a ^ 2 + b ^ 2) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (524288/358639 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro a b
  nlinarith only [sq_nonneg ((407/361 : ℝ) * a^2 - (211712/130321 : ℝ) * b^2)]

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (524288/358639 : ℝ) ≤ C := by
  let a := Real.sqrt (211712/130321 : ℝ)
  let b := Real.sqrt (407/361 : ℝ)
  have ha : a^2 = (211712/130321 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb : b^2 = (407/361 : ℝ) := Real.sq_sqrt (by norm_num)
  have hexpansion :
      ((a+(16/19 : ℝ)*b)^4+(a-(16/19 : ℝ)*b)^4)/2 =
        (a^2)^2 + (1536/361 : ℝ)*a^2*b^2 + (65536/130321 : ℝ)*(b^2)^2 := by ring
  have hw := hc.2 a b
  rw [hexpansion, ha, hb] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
