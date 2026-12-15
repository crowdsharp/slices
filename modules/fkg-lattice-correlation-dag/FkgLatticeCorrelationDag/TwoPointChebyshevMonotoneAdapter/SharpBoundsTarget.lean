import FkgLatticeCorrelationDag.Specs
import Mathlib.Tactic.Linarith

namespace FkgLatticeCorrelationDag.TwoPointChebyshevMonotoneAdapter

theorem two_pt_chebyshev_ok : Specs.TwoPointChebyshevMonotoneAdapterSpec := by
  intro a₀ a₁ b₀ b₁ ha hb
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

#print axioms two_pt_chebyshev_ok
end FkgLatticeCorrelationDag.TwoPointChebyshevMonotoneAdapter
