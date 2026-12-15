import GrahamPollakDag.Specs
import GrahamPollakDag.QuadraticEdgeIdentityAdapter
import GrahamPollakDag.UnderdeterminedKernelWitness
import GrahamPollakDag.PositiveSumSquaresAdapter
import GrahamPollakDag.ReductionGate

open scoped Classical

namespace SharpBounds

def isBicliquePartitionOfKn (n m : ℕ) (A B : Fin m → Finset (Fin n)) : Prop :=
  (∀ r : Fin m, Disjoint (A r) (B r)) ∧
  (∀ u v : Fin n, u < v →
    (Finset.univ.filter (fun r : Fin m =>
      (u ∈ A r ∧ v ∈ B r) ∨ (v ∈ A r ∧ u ∈ B r))).card = 1)

def target_conjecture : Prop :=
  ∀ (n m : ℕ), 2 ≤ n →
    ∀ (A B : Fin m → Finset (Fin n)),
      isBicliquePartitionOfKn n m A B →
      n - 1 ≤ m

theorem target_theorem : target_conjecture :=
  GrahamPollakDag.ReductionGate.reduction_gate_ok
    GrahamPollakDag.QuadraticEdgeIdentityAdapter.quadratic_edge_identity_ok
    GrahamPollakDag.UnderdeterminedKernelWitness.underdetermined_kernel_ok
    GrahamPollakDag.PositiveSumSquaresAdapter.positive_sum_squares_ok

#print axioms target_theorem

end SharpBounds
