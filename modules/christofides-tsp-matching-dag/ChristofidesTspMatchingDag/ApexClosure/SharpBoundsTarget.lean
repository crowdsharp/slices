import ChristofidesTspMatchingDag.Specs
import ChristofidesTspMatchingDag.EvenCycleTwoDisjointMatchingsWitness
import ChristofidesTspMatchingDag.ParityEdgeSumPartitionIdentityWitness
import ChristofidesTspMatchingDag.MinOfTwoHalfSumAdapter
import ChristofidesTspMatchingDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (k : ℕ) (d : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) → ℝ),
    (∀ u v : Fin (2 * (k + 1)), 0 ≤ d u v ∧ d u v = d v u) →
    (∀ u v w : Fin (2 * (k + 1)), d u w ≤ d u v + d v w) →
    ∀ cyc : Equiv.Perm (Fin (2 * (k + 1))),
      let tourCost := ∑ i : Fin (2 * (k + 1)),
        d (cyc i) (cyc ⟨(i.val + 1) % (2 * (k + 1)), Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos k))⟩)
      ∃ (eL eR : Fin (k + 1) → Fin (2 * (k + 1))),
        (∀ r : Fin (k + 1), eL r ≠ eR r) ∧
        (∀ r s : Fin (k + 1), r ≠ s → eL r ≠ eL s ∧ eL r ≠ eR s ∧ eR r ≠ eR s) ∧
        (∑ r : Fin (k + 1), d (eL r) (eR r)) ≤ (1 / 2 : ℝ) * tourCost

example : target_conjecture = ChristofidesTspMatchingDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  ChristofidesTspMatchingDag.ReductionGate.reduction_gate_ok
    ChristofidesTspMatchingDag.EvenCycleTwoDisjointMatchingsWitness.even_cycle_two_match_ok
    ChristofidesTspMatchingDag.ParityEdgeSumPartitionIdentityWitness.parity_edge_sum_id_ok
    ChristofidesTspMatchingDag.MinOfTwoHalfSumAdapter.min_of_two_half_ok

end SharpBounds
