import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Euler Polyhedron Linear Reduction: V - E + F = 2 ∧ 3F ≤ 2E → E ≤ 3V - 6 -/
noncomputable def lem_b64_euler_edge_reduction_spec : Prop :=
  ∀ V E F : ℝ, V - E + F = 2 → 3 * F ≤ 2 * E → E ≤ 3 * V - 6

theorem target_lemma : lem_b64_euler_edge_reduction_spec := by
  intro V E F h1 h2
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
