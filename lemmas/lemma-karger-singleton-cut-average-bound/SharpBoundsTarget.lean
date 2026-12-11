import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Karger Singleton-Degree Total-Weight Lower Bound (2E ≥ n · c) (`lemma-karger-singleton-cut-average-bound`): Sums minimum vertex cut-degree c across all n vertices to show total edge weight E = (1/2)∑ W_{ij} is at least n c / 2. -/
def lemma_karger_singleton_cut_average_bound_spec : Prop :=
  ∀ (n : ℕ) (W : Fin n → Fin n → ℝ) (c : ℝ),
    (∀ i : Fin n, c ≤ ∑ j : Fin n, W i j) →
    (n : ℝ) * c ≤ ∑ i : Fin n, ∑ j : Fin n, W i j

private theorem degreeSum {n : ℕ} (W : Fin n → Fin n → ℝ) (c : ℝ)
    (hc : ∀ i, c≤∑ j, W i j) : (n:ℝ)*c≤∑ i, ∑ j, W i j := by
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc i)

theorem target_lemma : lemma_karger_singleton_cut_average_bound_spec := by
  exact fun _ => degreeSum

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
