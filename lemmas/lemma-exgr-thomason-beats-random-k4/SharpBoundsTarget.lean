import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Thomason K₄ Non-Commonality: 1/33 < 1/32 = 2^{1 − 6}
CrowdSharp Structural Lemma `lemma-exgr-thomason-beats-random-k4` (Extremal & Ramsey Graph Theory — `summit-ramsey-turan-extremal-graph-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-thomason-beats-random-k4`. -/
def exgr_thomason_beats_random_k4 : Prop :=
  (1 : ℝ) / 33 < (1 : ℝ) / 32 ∧ (1 : ℝ) / 32 = 1 / ((2 : ℝ) ^ 5)

theorem target_lemma : exgr_thomason_beats_random_k4 := by
  norm_num [exgr_thomason_beats_random_k4]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
