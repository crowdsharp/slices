import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Off-Diagonal R(3, t) Constant Window: Shearer Upper (1) = 4 × Triangle-Free Lower (1/4)
CrowdSharp Structural Lemma `lemma-exgr-r3t-window-ratio-4` (Extremal & Ramsey Graph Theory — `summit-ramsey-turan-extremal-graph-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-r3t-window-ratio-4`. -/
def exgr_r3t_window_ratio_4 : Prop :=
  (4 : ℝ) * ((1 : ℝ) / 4) = 1 ∧ (1 : ℝ) / 4 < 1

theorem target_lemma : exgr_r3t_window_ratio_4 := by
  norm_num [exgr_r3t_window_ratio_4]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
