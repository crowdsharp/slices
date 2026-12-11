import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Shearer Beats Symmetric Lovász Local Lemma at Δ = 4: 1 / (5 · (27/10)) = 2/27 < 27/256 = (4−1)³/4⁴
CrowdSharp Structural Lemma `lemma-prob-shearer-beats-symmetric-lll-d4` (Probabilistic Combinatorics & Percolation — `summit-probabilistic-thresholds-percolation-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-shearer-beats-symmetric-lll-d4`. -/
def prob_shearer_beats_symmetric_lll_d4 : Prop :=
  (3 : ℝ) ^ 3 / (4 ^ 4) = 27 / 256 ∧ (2 : ℝ) / 27 < 27 / 256

theorem target_lemma : prob_shearer_beats_symmetric_lll_d4 := by
  norm_num [prob_shearer_beats_symmetric_lll_d4]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
