import LamportByzantine3f1Dag.Specs
import LamportByzantine3f1Dag.ExplicitMaxQuorumArithmeticAdapter
import LamportByzantine3f1Dag.QuorumBftThreeFPlusOneThresholdWitness
import LamportByzantine3f1Dag.ThreeNodeHexagonImpossibilityWitness
import LamportByzantine3f1Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n f : ℕ), 1 ≤ f →
    ((∃ Q : ℕ, Q ≤ n - f ∧ n + f + 1 ≤ 2 * Q) ↔ 3 * f + 1 ≤ n)) ∧
  (¬ ∃ (decL1 decL2 : Bool × Bool → Bool),
    (∀ t : Bool, decL1 (false, t) = false ∧ decL2 (false, t) = false) ∧
    (∀ t : Bool, decL1 (true, t) = true ∧ decL2 (true, t) = true) ∧
    (∀ b1 b2 : Bool, decL1 (b1, b2) = decL2 (b2, b1) ∧ decL1 (b1, b1) = decL2 (b1, b2)))

example : target_conjecture = LamportByzantine3f1Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
⟨LamportByzantine3f1Dag.QuorumBftThreeFPlusOneThresholdWitness.quorum_bft_3f1_ok,
    LamportByzantine3f1Dag.ThreeNodeHexagonImpossibilityWitness.hexagon_bft_imposs_ok⟩

end SharpBounds
