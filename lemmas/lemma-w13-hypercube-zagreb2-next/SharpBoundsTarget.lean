import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Hypercube Q_d Second Zagreb Index M₂(Q_d) at n=3 -/
noncomputable def lemma_w13_hypercube_zagreb2_next_spec : Prop :=
  (((3 : ℝ) ^ 3) * ((2 : ℝ) ^ (3 - 1))) = (108 : ℝ)

theorem target_lemma : lemma_w13_hypercube_zagreb2_next_spec := by
  unfold lemma_w13_hypercube_zagreb2_next_spec
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
