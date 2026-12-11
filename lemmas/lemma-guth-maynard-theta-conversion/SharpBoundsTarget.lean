import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Zero-Density-to-Short-Interval Exponent Conversion (θ = 1 − 1/A maps 30/13 ↦ 17/30) (`lemma-guth-maynard-theta-conversion`):
    Proves the exact rational Mobius conversion θ = 1 − 1/A sending Ingham's 12/5 ↦ 7/12 and Guth–Maynard's 30/13 ↦ 17/30. -/
def lemma_guth_maynard_theta_conversion_spec : Prop :=
  (1 : ℝ) - 1 / ((30 : ℝ) / 13) = (17 : ℝ) / 30 ∧
  (7 : ℝ) / 12 - (17 : ℝ) / 30 = (1 : ℝ) / 60

theorem target_lemma : lemma_guth_maynard_theta_conversion_spec := by
  norm_num [lemma_guth_maynard_theta_conversion_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
