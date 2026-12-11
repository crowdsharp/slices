import Mathlib.Algebra.BigOperators.Intervals

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Gyárfás–Lehel Exact Edge-Partition Arithmetic & Star-Sequence Decomposition of K_n (`lemma-gyarfas-lehel-edge-budget-identity`): Proves ∑_{k=1}^n (k − 1) = C(n, 2) and packs stars S₂, …, S_n edge-disjointly into K_n by centering S_k at vertex k − 1 connected to {0, …, k − 2}. -/
def lemma_gyarfas_lehel_edge_budget_identity_spec : Prop :=
  ∀ n : ℕ,
    2 * (∑ k ∈ Finset.range n, k) = n * (n - 1) ∧
    ∀ u v : Fin n, u ≠ v →
      ∃! k : Fin n, (k = max u v) ∧ (min u v < k)

theorem target_lemma : lemma_gyarfas_lehel_edge_budget_identity_spec := by
  intro n
  refine ⟨by simpa only [Nat.mul_comm 2] using Finset.sum_range_id_mul_two n, ?_⟩
  intro u v h
  refine ⟨max u v, ⟨rfl, ?_⟩, fun _ hk => hk.1⟩
  rcases lt_or_gt_of_ne h with h | h
  · simpa [min_eq_left h.le,max_eq_right h.le] using h
  · simpa [min_eq_right h.le,max_eq_left h.le] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
