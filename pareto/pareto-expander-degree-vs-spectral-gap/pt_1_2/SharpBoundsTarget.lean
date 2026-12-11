import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Explicit Regular Expander Degree d vs. Normalized Laplacian Spectral Gap μ₂ / d (`pareto-expander-degree-vs-spectral-gap`):
    2D degree d vs. normalized Laplacian spectral gap μ₂/d Pareto frontier over explicit simple regular graphs with n ≥ 2d. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 ≤ y ∧
  ∃ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ d ∧ 2 * d ≤ n ∧ (d : ℝ) ≤ x ∧
    (∀ u : Fin n, adj u u = false ∧ ((Finset.univ.filter (fun v : Fin n => adj u v = true)).card) = d) ∧
    (∀ u v : Fin n, adj u v = adj v u) ∧
    (∀ z : Fin n → ℝ, (∑ u : Fin n, z u = 0) →
      y * (d : ℝ) * (∑ u : Fin n, (z u) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (z u - z v) ^ 2 else 0))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (1) (2) := by
  let A (i j : Fin 2) := decide (i≠j)
  refine ⟨by norm_num,by norm_num,2,1,A,by decide,by decide,by norm_num,?_,?_,?_⟩
  · decide
  · decide
  · intro z hz
    simp [Fin.sum_univ_two] at hz
    norm_num [A,Fin.sum_univ_two] <;> nlinarith [sq_nonneg (z 0+z 1),show z 1 = -z 0 by linarith]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
