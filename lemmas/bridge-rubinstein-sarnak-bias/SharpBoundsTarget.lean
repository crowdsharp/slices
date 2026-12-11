import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Finite trigonometric sum envelope for the Rubinstein–Sarnak prime-race oscillation term. -/
def bridge_prime_race_envelope_spec : Prop :=
  ∀ (x : ℝ) (gammas : Finset ℝ), 0 < x → (∀ γ ∈ gammas, 0 < γ) →
    |∑ γ ∈ gammas, Real.sin (γ * Real.log x) / γ| ≤ ∑ γ ∈ gammas, 1 / γ

theorem target_lemma : bridge_prime_race_envelope_spec := by
  intro x s hx hs
  calc
    _ ≤ ∑ g∈s, |Real.sin (g*Real.log x)/g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun g hg => by
      rw [abs_div,abs_of_pos (hs g hg)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) (hs g hg).le)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
