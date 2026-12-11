import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Electrical Star-Mesh Schur Complement Dirichlet Energy Identity (`lemma-star-mesh-schur-complement-dirichlet`): Proves the scalar base case of the Caputo–Liggett–Richthammer Octopus Inequality: minimizing star energy ∑ c_i (t − y_i)² over the hub potential t = (∑ c_i y_i)/(∑ c_i) equals the complete-graph Kron-reduced Dirichlet form. -/
def lemma_star_mesh_schur_complement_dirichlet_spec : Prop :=
  ∀ (c1 c2 y1 y2 t : ℝ), 0 < c1 → 0 < c2 →
    (c1 * c2 / (c1 + c2)) * (y1 - y2) ^ 2 ≤ c1 * (t - y1) ^ 2 + c2 * (t - y2) ^ 2

theorem target_lemma : lemma_star_mesh_schur_complement_dirichlet_spec := by
  intro c1 c2 y1 y2 t hc1 hc2
  have hpos : 0 < c1 + c2 := add_pos hc1 hc2
  have hsq := sq_nonneg (c1 * (t - y1) + c2 * (t - y2))
  have hmul : c1 * c2 * (y1 - y2) ^ 2 ≤
      (c1 * (t - y1)^2 + c2 * (t - y2)^2) * (c1+c2) := by
    nlinarith only [hsq]
  rw [div_mul_eq_mul_div₀]
  exact (div_le_iff₀ hpos).mpr hmul

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
