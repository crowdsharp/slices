import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete Bipartite K_{n,n} First Zagreb M₁(K_{n,n}) Base n=2 -/
noncomputable def lemma_w16_knn_zagreb1_base_spec : Prop :=
  (2 * ((2 : ℝ) ^ 3)) = (16 : ℝ)

theorem target_lemma : lemma_w16_knn_zagreb1_base_spec := by
  norm_num [lemma_w16_knn_zagreb1_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
