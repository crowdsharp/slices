import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Asymmetric KL Vanishes at p = 1/4: D_KL(1/4 ‖ 1/4) = 0. -/
noncomputable def lemma_w12_kl_asym_zero_at_quarter_spec : Prop :=
  (1 / 4 : ℝ) * Real.log (4 * (1 / 4)) + (1 - 1 / 4) * Real.log ((4 / 3 : ℝ) * (1 - 1 / 4)) = 0

theorem target_lemma : lemma_w12_kl_asym_zero_at_quarter_spec := by
  unfold lemma_w12_kl_asym_zero_at_quarter_spec
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
