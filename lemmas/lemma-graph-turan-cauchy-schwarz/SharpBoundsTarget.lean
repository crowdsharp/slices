import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Turán Part-Size Cauchy–Schwarz Inequality (∑ a_i)² ≤ r ∑ a_i². -/
noncomputable def lemma_graph_turan_cauchy_schwarz_spec : Prop :=
  ∀ (r : ℕ) (f : Fin r → ℝ), (∑ i : Fin r, f i) ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, (f i) ^ 2

theorem target_lemma : lemma_graph_turan_cauchy_schwarz_spec := by
  intro r f
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r => (1:ℝ)) f

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
