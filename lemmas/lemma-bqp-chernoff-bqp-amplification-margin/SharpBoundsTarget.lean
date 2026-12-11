import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# BQP Completeness-Soundness Gap Margin: 2/3 - 1/3 = 1/3 > 0
CrowdSharp Structural Lemma `lemma-bqp-chernoff-bqp-amplification-margin` (BQP & Quantum Complexity — `summit-bqp-vs-ph-quantum-advantage`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-chernoff-bqp-amplification-margin`. -/
def bqp_chernoff_bqp_amplification_margin : Prop :=
  ((2 : ℝ) / 3 - (1 : ℝ) / 3 = (1 : ℝ) / 3) ∧ ((1 : ℝ) / 3 > 0)

theorem target_lemma : bqp_chernoff_bqp_amplification_margin := by
  norm_num [bqp_chernoff_bqp_amplification_margin]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
