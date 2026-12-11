import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# BBCMW Degree-2T Bound: deg(p) ≤ 2T ⇒ T ≥ deg(p)/2
CrowdSharp Structural Lemma `lemma-bqp-bbcmw-degree-2t` (BQP & Quantum Complexity — `summit-bqp-vs-ph-quantum-advantage`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-bbcmw-degree-2t`. -/
def bqp_bbcmw_degree_2t : Prop :=
  ∀ d T : ℝ, d ≤ 2 * T → d / 2 ≤ T

theorem target_lemma : bqp_bbcmw_degree_2t := by
  intro d T h
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
