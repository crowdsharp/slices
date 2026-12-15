import Mathlib.Basic.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-bonami-supercritical-l4-rho-18-25` — Discrete Harmonic Analysis · Supercritical Hypercontractivity):
    Bonami–Beckner Supercritical Two-Point L²→L⁴ Noise Ratio at ρ = 18/25.
    Exact boolean two-point fourth-moment inflation factor 8ρ⁴/(6ρ²−1−ρ⁴) = 839808/719399 at correlation ρ = 18/25 > 1/√3, interpolating between Bonami's threshold 1 and Clarkson's ρ=1 constant 2. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ,
    ((a + ((18 : ℝ) / (25 : ℝ)) * b) ^ 4 + (a - ((18 : ℝ) / (25 : ℝ)) * b) ^ 4) / 2 ≤ C * (a ^ 2 + b ^ 2) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (839808/719399 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro a b
  nlinarith only [sq_nonneg ((347/625 : ℝ) * a^2 - (502524/390625 : ℝ) * b^2)]

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (839808/719399 : ℝ) ≤ C := by
  let a := Real.sqrt (502524/390625 : ℝ)
  let b := Real.sqrt (347/625 : ℝ)
  have ha : a^2 = (502524/390625 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb : b^2 = (347/625 : ℝ) := Real.sq_sqrt (by norm_num)
  have hexpansion :
      ((a+(18/25 : ℝ)*b)^4+(a-(18/25 : ℝ)*b)^4)/2 =
        (a^2)^2 + (1944/625 : ℝ)*a^2*b^2 + (104976/390625 : ℝ)*(b^2)^2 := by ring
  have hw := hc.2 a b
  rw [hexpansion, ha, hb] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
