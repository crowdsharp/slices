import TwinBrunSieve.Pass119.BrunSixteenNineRungs119

open TwinBrunSieve TwinBrunSieve.Certificate77

/-- Brun's constant bound from the two published finite-table inequalities. -/
theorem bruns_constant_b2_bound
    (hprefix : brunPrefix x0 ≤ (1840518 : ℝ) / 10^6)
    (hcount : 3023463123235320 ≤ twinPrimeCount x0) :
    brunConstant < (227945721 : ℝ) / 10^8 :=
  TwinBrunSieve.MasterCoordinator.brun_ceiling_sixteen_nine_rungs_of_prefix hprefix hcount

#print axioms bruns_constant_b2_bound
