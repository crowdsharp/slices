import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- 1D Ptolemy Algebraic Identity: (a-c)(b-d) = (a-b)(c-d) + (a-d)(b-c) -/
noncomputable def lem_b68_ptolemy_1d_identity_spec : Prop :=
  ∀ a b c d : ℝ, (a - c) * (b - d) = (a - b) * (c - d) + (a - d) * (b - c)

theorem target_lemma : lem_b68_ptolemy_1d_identity_spec := by
  intro a b c d
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
