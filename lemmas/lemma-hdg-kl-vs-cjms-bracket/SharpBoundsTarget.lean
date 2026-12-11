import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# High-Dim Sphere Packing Exponent Bracket: 0.5990 < 1 (KL Upper vs. CJMS Lower)
CrowdSharp Structural Lemma `lemma-hdg-kl-vs-cjms-bracket` (`summit-kls-bourgain-slicing-highdim`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-hdg-kl-vs-cjms-bracket`. -/
def hdg_kl_vs_cjms_bracket : Prop :=
  (599 : ℝ) / 1000 < 1 ∧ (1 : ℝ) - (599 : ℝ) / 1000 = (401 : ℝ) / 1000

theorem target_lemma : hdg_kl_vs_cjms_bracket := by
  norm_num [hdg_kl_vs_cjms_bracket]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
