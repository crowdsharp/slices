import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Exponent arithmetic of the Ingham–Huxley bridge: A ≥ 2 and θ > 1 - 1/A ensure A(1 - θ) < 1. -/
def bridge_ingham_exponent_spec : Prop :=
  ∀ (A θ : ℝ), 2 ≤ A → 1 - 1 / A < θ → θ ≤ 1 →
    A * (1 - θ) < 1

theorem target_lemma : bridge_ingham_exponent_spec := by
  intro A θ hA hθ _
  have hp : 0<A := by linarith
  have h : 1-θ < 1/A := by linarith
  simpa only [mul_comm] using (lt_div_iff₀ hp).mp h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
