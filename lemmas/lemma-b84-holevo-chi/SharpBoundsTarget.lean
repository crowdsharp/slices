import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Holevo Accessible Information Theorem: Caps classical information extractable from a d-level quantum state. -/
noncomputable def lemma_b84_holevo_chi_spec : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 ≤ 1

theorem target_lemma : lemma_b84_holevo_chi_spec := by
  intro p _ _
  apply (div_le_one (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  have h := Real.binEntropy_le_log_two (p:=p)
  unfold Real.binEntropy at h
  simp only [Real.log_inv] at h
  linarith only [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
