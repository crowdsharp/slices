import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Triangle Kirchhoff Resistance Index Kf(C₃) = 2. -/
noncomputable def lemma_w5_graph_kirchhoff_c3_spec : Prop :=
  (((3 : ℝ) ^ 3 - 3) / 12) = 2

theorem target_lemma : lemma_w5_graph_kirchhoff_c3_spec := by
  norm_num [lemma_w5_graph_kirchhoff_c3_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
