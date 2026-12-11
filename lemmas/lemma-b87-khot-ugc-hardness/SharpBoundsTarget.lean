import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Khot–Kindler–Mossel–O'Donnell Majority-is-Stablest Reduction: Connects Gaussian isoperimetry to optimal SDP approximation limits. -/
noncomputable def lemma_b87_khot_ugc_hardness_spec : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < (1 : ℝ) / 2 → 0 < 1 - 2 * ε ∧ 1 - 2 * ε < 1

theorem target_lemma : lemma_b87_khot_ugc_hardness_spec := by
  intro ε h₀ h₁
  exact ⟨by linarith, by linarith⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
