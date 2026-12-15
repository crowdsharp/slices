import Mathlib.Basic.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-bonami-supercritical-l4-rho-19-31` — Discrete Harmonic Analysis · Supercritical Hypercontractivity):
    Bonami–Beckner Supercritical Two-Point L²→L⁴ Noise Ratio at ρ = 19/31.
    Exact boolean two-point fourth-moment inflation factor 8ρ⁴/(6ρ²−1−ρ⁴) = 260642/256921 at correlation ρ = 19/31 > 1/√3, interpolating between Bonami's threshold 1 and Clarkson's ρ=1 constant 2. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ,
    ((a + ((19 : ℝ) / (31 : ℝ)) * b) ^ 4 + (a - ((19 : ℝ) / (31 : ℝ)) * b) ^ 4) / 2 ≤ C * (a ^ 2 + b ^ 2) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (260642/256921 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro a b
  nlinarith only [sq_nonneg ((122/961 : ℝ) * a^2 - (910442/923521 : ℝ) * b^2)]

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (260642/256921 : ℝ) ≤ C := by
  let a := Real.sqrt (910442/923521 : ℝ)
  let b := Real.sqrt (122/961 : ℝ)
  have ha : a^2 = (910442/923521 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb : b^2 = (122/961 : ℝ) := Real.sq_sqrt (by norm_num)
  have hexpansion :
      ((a+(19/31 : ℝ)*b)^4+(a-(19/31 : ℝ)*b)^4)/2 =
        (a^2)^2 + (2166/961 : ℝ)*a^2*b^2 + (130321/923521 : ℝ)*(b^2)^2 := by ring
  have hw := hc.2 a b
  rw [hexpansion, ha, hb] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
