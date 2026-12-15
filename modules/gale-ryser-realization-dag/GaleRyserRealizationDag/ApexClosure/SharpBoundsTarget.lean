import GaleRyserRealizationDag.Specs
import GaleRyserRealizationDag.BinaryMatrixImpliesConjugateMajorizationWitness
import GaleRyserRealizationDag.ZeroColumnsGaleRyserEliminator
import GaleRyserRealizationDag.ConjugateMajorizationImpliesRealizationWitness
import GaleRyserRealizationDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (m n : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ),
    (∀ i₁ i₂ : Fin m, i₁ ≤ i₂ → r i₂ ≤ r i₁) →
    ((∃ M : Fin m → Fin n → ℕ,
      (∀ i : Fin m, ∀ j : Fin n, M i j = 0 ∨ M i j = 1) ∧
      (∀ i : Fin m, ∑ j : Fin n, M i j = r i) ∧
      (∀ j : Fin n, ∑ i : Fin m, M i j = c j)) ↔
     ((∑ i : Fin m, r i = ∑ j : Fin n, c j) ∧
      (∀ K : ℕ, K ≤ m →
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < K), r i) ≤
        (∑ j : Fin n, min (c j) K))))

example : target_conjecture = GaleRyserRealizationDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  GaleRyserRealizationDag.ReductionGate.reduction_gate_ok
    GaleRyserRealizationDag.BinaryMatrixImpliesConjugateMajorizationWitness.bin_mat_conj_maj_ok
    GaleRyserRealizationDag.ConjugateMajorizationImpliesRealizationWitness.conj_maj_realize_ok

end SharpBounds
