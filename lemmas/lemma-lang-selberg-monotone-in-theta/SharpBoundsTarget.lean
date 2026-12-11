import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Selberg Eigenvalue Monotonicity: 0 ≤ θ₁ ≤ θ₂ ⟹ 1/4 − θ₂² ≤ 1/4 − θ₁²
CrowdSharp Structural Lemma `lemma-lang-selberg-monotone-in-theta` (Langlands Program — `summit-selberg-eigenvalue-quarter-conjecture`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-lang-selberg-monotone-in-theta`. -/
def lang_selberg_monotone_in_theta : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → θ₁ ≤ θ₂ → (1 : ℝ) / 4 - θ₂ ^ 2 ≤ (1 : ℝ) / 4 - θ₁ ^ 2

theorem target_lemma : lang_selberg_monotone_in_theta := by
  intro θ₁ θ₂ h₁ h₁₂
  have h₂ : 0 ≤ θ₂ := h₁.trans h₁₂
  have hsq := mul_le_mul h₁₂ h₁₂ h₁ h₂
  nlinarith only [hsq]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
