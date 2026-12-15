import DvirKakeyaDag.Specs
import DvirKakeyaDag.SimplexMonomialCountAdapter
import DvirKakeyaDag.HomogeneousInterpolationWitness
import DvirKakeyaDag.DirectionalTopSliceAdapter
import DvirKakeyaDag.ReductionGate

open scoped Classical

namespace SharpBounds

def isFiniteFieldKakeya {q n : ℕ} [Fact (Nat.Prime q)] (K : Finset (Fin n → ZMod q)) : Prop :=
  ∀ v : Fin n → ZMod q, (∃ i : Fin n, v i ≠ 0) →
    ∃ a : Fin n → ZMod q, ∀ t : ZMod q, (fun i => a i + t * v i) ∈ K

def target_conjecture : Prop :=
  ∀ (q n : ℕ) [Fact (Nat.Prime q)], 1 ≤ n →
    ∀ K : Finset (Fin n → ZMod q),
      isFiniteFieldKakeya K →
      Nat.choose (q + n - 1) n ≤ K.card

theorem target_theorem : target_conjecture :=
  DvirKakeyaDag.ReductionGate.reduction_gate_ok
    DvirKakeyaDag.SimplexMonomialCountAdapter.simplex_monomial_count_ok
    DvirKakeyaDag.HomogeneousInterpolationWitness.homogeneous_interpolation_ok
    DvirKakeyaDag.DirectionalTopSliceAdapter.directional_top_slice_ok

#print axioms target_theorem

end SharpBounds
