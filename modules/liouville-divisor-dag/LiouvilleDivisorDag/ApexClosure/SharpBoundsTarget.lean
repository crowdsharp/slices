import LiouvilleDivisorDag.Specs
import LiouvilleDivisorDag.PrimePowerDivisorSumAdapter
import LiouvilleDivisorDag.NicomachusCubesWitness
import LiouvilleDivisorDag.CoprimeDivisorMultiplicativityWitness
import LiouvilleDivisorDag.ReductionGate

open scoped Classical

namespace SharpBounds

def tauNat (d : ℕ) : ℕ := d.divisors.card

def target_conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∑ d ∈ n.divisors, (tauNat d) ^ 3) = (∑ d ∈ n.divisors, tauNat d) ^ 2

theorem target_theorem : target_conjecture :=
  LiouvilleDivisorDag.ReductionGate.reduction_gate_ok
    LiouvilleDivisorDag.PrimePowerDivisorSumAdapter.prime_power_divisor_sum_ok
    LiouvilleDivisorDag.NicomachusCubesWitness.nicomachus_cubes_ok
    LiouvilleDivisorDag.CoprimeDivisorMultiplicativityWitness.coprime_multiplicativity_ok

#print axioms target_theorem

end SharpBounds
