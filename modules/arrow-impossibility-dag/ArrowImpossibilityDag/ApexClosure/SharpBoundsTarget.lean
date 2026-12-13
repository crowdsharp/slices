import ArrowImpossibilityDag.Specs
import ArrowImpossibilityDag.SingleVoterUnanimityDictatorEliminator
import ArrowImpossibilityDag.ThreeAlternativesProfileExtensionAdapter
import ArrowImpossibilityDag.MultiVoterPivotalDictatorWitness
import ArrowImpossibilityDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n m : ℕ)
    (F : (Fin n → { r : Fin m → Fin m // Function.Bijective r }) → { r : Fin m → Fin m // Function.Bijective r }),
    1 ≤ n → 3 ≤ m →
    (∀ prof (a b : Fin m), (∀ i : Fin n, (prof i).1 a < (prof i).1 b) → (F prof).1 a < (F prof).1 b) →
    (∀ prof₁ prof₂ (a b : Fin m),
      (∀ i : Fin n, ((prof₁ i).1 a < (prof₁ i).1 b ↔ (prof₂ i).1 a < (prof₂ i).1 b)) →
      ((F prof₁).1 a < (F prof₁).1 b ↔ (F prof₂).1 a < (F prof₂).1 b)) →
    ∃ d : Fin n, ∀ prof (a b : Fin m), (prof d).1 a < (prof d).1 b → (F prof).1 a < (F prof).1 b

example : target_conjecture = ArrowImpossibilityDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  ArrowImpossibilityDag.ReductionGate.reduction_gate_ok
    ArrowImpossibilityDag.SingleVoterUnanimityDictatorEliminator.single_voter_dictator_ok
    ArrowImpossibilityDag.MultiVoterPivotalDictatorWitness.multi_voter_pivotal_dictator_ok

end SharpBounds
