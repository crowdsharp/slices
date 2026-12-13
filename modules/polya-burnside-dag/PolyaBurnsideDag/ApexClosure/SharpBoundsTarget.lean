import PolyaBurnsideDag.Specs
import PolyaBurnsideDag.GcdGroupingSumAdapter
import PolyaBurnsideDag.CyclicShiftFixedPointAdapter
import PolyaBurnsideDag.CyclicOrbitDivisibilityWitness
import PolyaBurnsideDag.ReductionGate

open scoped Classical

namespace SharpBounds

def necklaceBurnsideSum (n k : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, Nat.totient (n / d) * (k ^ d)

def target_conjecture : Prop :=
  ∀ n k : ℕ, 1 ≤ n → n ∣ necklaceBurnsideSum n k

theorem target_theorem : target_conjecture :=
  PolyaBurnsideDag.ReductionGate.reduction_gate_ok
    PolyaBurnsideDag.GcdGroupingSumAdapter.gcd_grouping_sum_ok
    PolyaBurnsideDag.CyclicShiftFixedPointAdapter.cyclic_shift_fixed_point_ok
    PolyaBurnsideDag.CyclicOrbitDivisibilityWitness.cyclic_orbit_divisibility_ok

#print axioms target_theorem

end SharpBounds
