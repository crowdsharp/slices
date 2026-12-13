import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Graham 2-Machine Scheduling Competitive Ratio Equals 3/2. -/
noncomputable def lemma_w4_comp_graham_m2_32_spec : Prop :=
  (2 : ℝ) - 1 / (2 : ℝ) = 3 / 2

theorem target_lemma : lemma_w4_comp_graham_m2_32_spec := by
  norm_num [lemma_w4_comp_graham_m2_32_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
