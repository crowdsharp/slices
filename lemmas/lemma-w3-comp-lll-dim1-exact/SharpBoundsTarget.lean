import Mathlib.Basic.Real.Basic

namespace CrowdSharp.Lemmas

/-- 1D Lattice Reduction is Exact: LLL Factor 2^0 = 1. -/
noncomputable def lemma_w3_comp_lll_dim1_exact_spec : Prop :=
  (2 : ℝ) ^ (0 : ℕ) = 1

theorem target_lemma : lemma_w3_comp_lll_dim1_exact_spec := by
  unfold lemma_w3_comp_lll_dim1_exact_spec
  exact pow_zero (2 : ℝ)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
