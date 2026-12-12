import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_strong_edge_greedy_vs_en : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_strong_edge_greedy_vs_en := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-strong-edge-greedy-vs-en`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-strong-edge-greedy-vs-en/ (exclude .lake/) -/



/-!
# Strong Edge-Coloring Gap: Erdős–Nešetřil Conjecture 5/4 < 2 (Greedy Quadratic Multiplier)
CrowdSharp Structural Lemma `lemma-exgr-strong-edge-greedy-vs-en` (Extremal & Ramsey Graph Theory — `summit-brooks-vizing-grotzsch`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-strong-edge-greedy-vs-en`. -/
def exgr_strong_edge_greedy_vs_en : Prop :=
  (5 : ℝ) / 4 < 2

theorem target_lemma : exgr_strong_edge_greedy_vs_en := by
  unfold exgr_strong_edge_greedy_vs_en
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
