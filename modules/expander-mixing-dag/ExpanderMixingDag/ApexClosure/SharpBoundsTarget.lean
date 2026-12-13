import ExpanderMixingDag.Specs
import ExpanderMixingDag.EdgeCountFilterAdapter
import ExpanderMixingDag.CenteredIndicatorAdapter
import ExpanderMixingDag.SymmetricPolarizationWitness
import ExpanderMixingDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n d : ℕ) (lam : ℝ) (adj : Fin n → Fin n → Bool),
    1 ≤ n → 0 ≤ lam →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (∀ x : Fin n → ℝ, (∑ u : Fin n, x u = 0) →
      |∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then x u * x v else 0)| ≤ lam * ∑ u : Fin n, (x u) ^ 2) →
    ∀ S T : Finset (Fin n),
      (((((S ×ˢ T).filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card : ℝ) -
        ((d : ℝ) * (S.card : ℝ) * (T.card : ℝ)) / (n : ℝ)) ^ 2) ≤
      (lam ^ 2) * (S.card : ℝ) * (T.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (T.card : ℝ) / (n : ℝ))

example : target_conjecture = ExpanderMixingDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  ExpanderMixingDag.ReductionGate.reduction_gate_ok
    ExpanderMixingDag.EdgeCountFilterAdapter.edge_count_filter_ok
    ExpanderMixingDag.CenteredIndicatorAdapter.centered_indicator_ok
    ExpanderMixingDag.SymmetricPolarizationWitness.symmetric_polarization_ok

end SharpBounds
