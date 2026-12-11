import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Ladder Eigenvalue Conjugate Sum (2+√3) + (2-√3) = 4. -/
noncomputable def lemma_w7_ladder_eigenvalue_sum_spec : Prop :=
  (2 + Real.sqrt 3) + (2 - Real.sqrt 3) = 4

theorem target_lemma : lemma_w7_ladder_eigenvalue_sum_spec := by
  unfold lemma_w7_ladder_eigenvalue_sum_spec
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
