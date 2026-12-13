import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- d-Regular Bipartite Hall Condition Step -/
noncomputable def lem_b73_hall_regular_step_spec : Prop :=
  ∀ d s ns : ℝ, 1 ≤ d → d * s ≤ d * ns → s ≤ ns

theorem target_lemma : lem_b73_hall_regular_step_spec := by
  intro d s ns hd h
  exact (mul_le_mul_iff_of_pos_left (by linarith : 0 < d)).1 h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
