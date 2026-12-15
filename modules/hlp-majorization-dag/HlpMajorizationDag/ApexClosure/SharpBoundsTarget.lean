import HlpMajorizationDag.Specs
import HlpMajorizationDag.DoublyStochasticProductClosureAdapter
import HlpMajorizationDag.DoublyStochasticImpliesMajorizationWitness
import HlpMajorizationDag.MajorizationImpliesDoublyStochasticWitness
import HlpMajorizationDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ),
    (∀ i j : Fin n, i ≤ j → x j ≤ x i ∧ y j ≤ y i) →
    (((∑ i : Fin n, x i = ∑ i : Fin n, y i) ∧
      (∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x i) ≤
                    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), y i))) ↔
     (∃ M : Fin n → Fin n → ℝ,
       (∀ i j : Fin n, 0 ≤ M i j) ∧
       (∀ i : Fin n, ∑ j : Fin n, M i j = 1) ∧
       (∀ j : Fin n, ∑ i : Fin n, M i j = 1) ∧
       (∀ i : Fin n, x i = ∑ j : Fin n, M i j * y j)))

example : target_conjecture = HlpMajorizationDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  HlpMajorizationDag.ReductionGate.reduction_gate_ok
    HlpMajorizationDag.DoublyStochasticImpliesMajorizationWitness.ds_implies_majorization_ok
    HlpMajorizationDag.MajorizationImpliesDoublyStochasticWitness.majorization_implies_ds_ok

end SharpBounds
