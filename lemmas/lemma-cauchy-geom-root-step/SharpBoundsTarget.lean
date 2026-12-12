import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Geometric Series Step for Cauchy Root Bound: ∑_{k<n} |z|^k = (|z|^n - 1)/(|z| - 1) -/
noncomputable def lemma_cauchy_geom_root_step_spec : Prop :=
  ∀ (n : ℕ) (r : ℝ), (r - 1) * (∑ k : Fin n, r ^ k.1) = r ^ n - 1

theorem target_lemma : lemma_cauchy_geom_root_step_spec := by
  intro n r
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => r^k)]
  exact mul_geom_sum r n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
