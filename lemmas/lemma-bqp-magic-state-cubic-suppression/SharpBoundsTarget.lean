import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Bravyi–Kitaev 15-to-1 Cubic Error Suppression: 35 p³ < p for 0 < p < 1/6
CrowdSharp Structural Lemma `lemma-bqp-magic-state-cubic-suppression` (BQP & Quantum Complexity — `summit-qma-qpcp-qip-fault-tolerance`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-magic-state-cubic-suppression`. -/
def bqp_magic_state_cubic_suppression : Prop :=
  ∀ p : ℝ, 0 < p → p < (1 : ℝ) / 6 → 35 * p ^ 3 < p

theorem target_lemma : bqp_magic_state_cubic_suppression := by
  intro p hp hub
  have hscaled : 6 * p < 1 := by linarith
  have h₁ := mul_lt_mul_of_pos_right hscaled hp
  have h₂ := mul_lt_mul_of_pos_right (show 6 * p ^ 2 < p by nlinarith only [h₁]) hp
  nlinarith only [pow_pos hp 3, h₁, h₂]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
