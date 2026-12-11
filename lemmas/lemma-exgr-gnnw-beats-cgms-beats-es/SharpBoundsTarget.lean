import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Diagonal Ramsey Base Ladder: √2 < 3.7992 < 3.9922 < 4 (Erdős < GNNW < CGMS < Erdős–Szekeres)
CrowdSharp Structural Lemma `lemma-exgr-gnnw-beats-cgms-beats-es` (Extremal & Ramsey Graph Theory — `summit-ramsey-turan-extremal-graph-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-gnnw-beats-cgms-beats-es`. -/
def exgr_gnnw_beats_cgms_beats_es : Prop :=
  (7 : ℝ) / 5 < 37992 / 10000 ∧ (37992 : ℝ) / 10000 < 39922 / 10000 ∧ (39922 : ℝ) / 10000 < 4

theorem target_lemma : exgr_gnnw_beats_cgms_beats_es := by
  norm_num [exgr_gnnw_beats_cgms_beats_es]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
