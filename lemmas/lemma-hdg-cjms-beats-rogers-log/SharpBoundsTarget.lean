import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# CJMS (2023) Factor (1/2) log d Beats Constant 1 for All d ≥ e²
CrowdSharp Structural Lemma `lemma-hdg-cjms-beats-rogers-log` (`summit-kls-bourgain-slicing-highdim`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-hdg-cjms-beats-rogers-log`. -/
def hdg_cjms_beats_rogers_log : Prop :=
  ∀ d : ℝ, Real.exp 2 ≤ d → (1 : ℝ) / 2 * Real.log d ≥ 1

theorem target_lemma : hdg_cjms_beats_rogers_log := by
  intro d hd
  have h := Real.strictMonoOn_log.monotoneOn (show Real.exp 2 ∈ Set.Ioi (0 : ℝ) from Real.exp_pos _)
    (show d ∈ Set.Ioi (0 : ℝ) from (Real.exp_pos 2).trans_le hd) hd
  rw [Real.log_exp] at h
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
