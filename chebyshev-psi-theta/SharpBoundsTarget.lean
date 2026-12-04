import V8ElementaryPrimePowerGap

namespace Chebyshev

/-- The sum of Mathlib's von Mangoldt function up to the real endpoint. -/
noncomputable abbrev psi : ℝ → ℝ := JacobsthalFormal.mangoldtSummatory

/-- The sum of natural prime logarithms up to the real endpoint. -/
noncomputable abbrev theta : ℝ → ℝ := JacobsthalFormal.primeThetaSummatory

end Chebyshev

theorem chebyshev_psi_theta_bound {x : ℝ} (hx : 0 < x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x < 2 * Real.sqrt x :=
  JacobsthalFormal.V8Transfer.prime_power_gap hx

#print axioms chebyshev_psi_theta_bound
