import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Hypercube Q_d Second Zagreb Index M₂(Q_d) Base n=2 -/
noncomputable def lemma_w13_hypercube_zagreb2_base_spec : Prop :=
  (((2 : ℝ) ^ 3) * ((2 : ℝ) ^ (2 - 1))) = (16 : ℝ)

theorem target_lemma : lemma_w13_hypercube_zagreb2_base_spec := by
  unfold lemma_w13_hypercube_zagreb2_base_spec
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
