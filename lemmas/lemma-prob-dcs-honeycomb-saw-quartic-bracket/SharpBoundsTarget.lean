import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Duminil-Copin–Smirnov Honeycomb SAW Constant Bracket: 1.84775 < √(2 + √2) < 1.84776 via ((x² − 2)² ≷ 2)
CrowdSharp Structural Lemma `lemma-prob-dcs-honeycomb-saw-quartic-bracket` (Probabilistic Combinatorics & Percolation — `summit-probabilistic-thresholds-percolation-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-dcs-honeycomb-saw-quartic-bracket`. -/
def prob_dcs_honeycomb_saw_quartic_bracket : Prop :=
  (((184775 : ℝ) / 100000) ^ 2 - 2) ^ 2 < 2 ∧ (2 : ℝ) < (((184776 : ℝ) / 100000) ^ 2 - 2) ^ 2

theorem target_lemma : prob_dcs_honeycomb_saw_quartic_bracket := by
  norm_num [prob_dcs_honeycomb_saw_quartic_bracket]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
