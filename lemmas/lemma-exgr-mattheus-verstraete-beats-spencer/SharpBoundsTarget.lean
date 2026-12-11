import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Off-Diagonal R(4, t) Exponent Leap: 5/2 < 3 (Spencer 1977 → Mattheus–Verstraete 2024)
CrowdSharp Structural Lemma `lemma-exgr-mattheus-verstraete-beats-spencer` (Extremal & Ramsey Graph Theory — `summit-ramsey-turan-extremal-graph-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-mattheus-verstraete-beats-spencer`. -/
def exgr_mattheus_verstraete_beats_spencer : Prop :=
  (5 : ℝ) / 2 < 3

theorem target_lemma : exgr_mattheus_verstraete_beats_spencer := by
  norm_num [exgr_mattheus_verstraete_beats_spencer]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
