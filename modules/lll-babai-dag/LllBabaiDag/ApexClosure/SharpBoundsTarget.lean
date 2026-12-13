import LllBabaiDag.Specs
import LllBabaiDag.LovaszGeometricDecayAdapter
import LllBabaiDag.TopIndexTriangularAdapter
import LllBabaiDag.GramSchmidtPythagoreanWitness
import LllBabaiDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (b b_star : Fin n → (Fin n → ℝ)) (μ : Fin n → Fin n → ℝ),
    (hn : 1 ≤ n) →
    (∀ i k : Fin n, i ≠ k → ∑ c : Fin n, b_star i c * b_star k c = 0) →
    (∀ i : Fin n, (∀ j : Fin n, i < j → μ i j = 0) ∧ μ i i = 1 ∧ (∀ j : Fin n, j < i → |μ i j| ≤ (1 / 2 : ℝ))) →
    (∀ i c : Fin n, b i c = ∑ j : Fin n, μ i j * b_star j c) →
    (∀ i j : Fin n, j.val + 1 = i.val →
      (3 / 4 : ℝ) * (∑ c : Fin n, (b_star j c) ^ 2) ≤
        (∑ c : Fin n, (b_star i c) ^ 2) + ((μ i j) ^ 2) * (∑ c : Fin n, (b_star j c) ^ 2)) →
    ∀ z : Fin n → ℤ, (∃ i : Fin n, z i ≠ 0) →
      (∑ c : Fin n, (b ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ c) ^ 2) ≤
        ((2 : ℝ) ^ (n - 1)) * (∑ c : Fin n, (∑ i : Fin n, (z i : ℝ) * b i c) ^ 2)

example : target_conjecture = LllBabaiDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  LllBabaiDag.ReductionGate.reduction_gate_ok
    LllBabaiDag.LovaszGeometricDecayAdapter.lovasz_geometric_decay_ok
    LllBabaiDag.TopIndexTriangularAdapter.top_index_triangular_ok
    LllBabaiDag.GramSchmidtPythagoreanWitness.gram_schmidt_pythagorean_ok

end SharpBounds
