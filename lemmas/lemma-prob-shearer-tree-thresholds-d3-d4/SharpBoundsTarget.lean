/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.prob_shearer_tree_thresholds_d3_d4 : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : prob_shearer_tree_thresholds_d3_d4 := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-prob-shearer-tree-thresholds-d3-d4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-shearer-tree-thresholds-d3-d4/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Shearer Tree-Optimal LLL Descent: Δ = 4 (27/256) < Δ = 3 (4/27) < Δ = 2 (1/4)
CrowdSharp Structural Lemma `lemma-prob-shearer-tree-thresholds-d3-d4` (Probabilistic Combinatorics & Percolation — `summit-lovasz-local-lemma-asymmetric`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-shearer-tree-thresholds-d3-d4`. -/
def prob_shearer_tree_thresholds_d3_d4 : Prop :=
  (27 : ℝ) / 256 < 4 / 27 ∧ (4 : ℝ) / 27 < 1 / 4

theorem target_lemma : prob_shearer_tree_thresholds_d3_d4 := by
  constructor <;> norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
